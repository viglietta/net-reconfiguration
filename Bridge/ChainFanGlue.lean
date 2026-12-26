import Bridge.ChainFanFaces

namespace Bridge.Chain.Cuts.FanPath
open ConvexUnfolding MaskAdapter SectionI SectionI.Fib SectionI.Fib.CT
open SectionH.CountingExterior.ExteriorMesh TriangleSemantics
open BinaryTarget (Data FacetLabel faceLabels containsVertex)
open SingleCut Patch ColumnFaces

noncomputable section
set_option maxHeartbeats 600000
variable {ι : Type} {d : Problem ι} {x y z w c p q L : Nat} {D : Data} {M : Mesh}
    {mask : List Bool} {H : Nat → Rat} {V : Nat → Fin 3 → Point Rat}
    {X Lay : Nat → Triangle Rat} {s B : Rat}
    (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (route : RouteValid M mask (traversal M mask))
    (frame : InFrame d D M mask p q H X Lay V s B)

theorem at_edge (hz : z < 2697) (pair : Hinge.Pair (E0 z).1 (E0 z).2 x y)
    {f : FacetLabel} (a : containsVertex f (fixed d x) = true)
    (b : containsVertex f (fixed d y) = true) :
    HullRows.carries f (HullRows.side (fixed d) (E0 z)) := by
  have ne : fixed d (E0 z).1 ≠ fixed d (E0 z).2 :=
    fun e => Nat.ne_of_lt (RegisteredPatch.ordered z hz) (fixed_injective d e)
  have hits : containsVertex f (fixed d (E0 z).1) = true ∧
      containsVertex f (fixed d (E0 z).2) = true := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨a,b⟩
    · exact ⟨b,a⟩
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · simp only [HullRows.carries,HullRows.side,Nat.min_eq_left (Nat.le_of_lt lt),
      Nat.max_eq_right (Nat.le_of_lt lt)]
    exact ⟨lt,hits⟩
  · simp only [HullRows.carries,HullRows.side,Nat.min_eq_right (Nat.le_of_lt gt),
      Nat.max_eq_left (Nat.le_of_lt gt)]
    exact ⟨gt,hits.2,hits.1⟩

include reg route frame

theorem fixed_glue (hc : c < 3) (hx : node c x) (mem : y ∈ outerNb x)
    (hz : z < 2697) (pair : Hinge.Pair (E0 z).1 (E0 z).2 x y)
    (bit : mask.getD (reg.join.edge z) false = true) :
    let t := fan reg mask H V
    Glue (vel D M mask t) (lf d D M mask t) (fixed d x) (fixed d y) := by
  intro t
  obtain ⟨u,v⟩ := fixed_incidence hc hx mem
  obtain ⟨f,hf,a,fx,fy⟩ := named_fixed (H:=H) (V:=V) reg u
  obtain ⟨g,hg,b,gy,gx⟩ := named_fixed (H:=H) (V:=V) reg v
  unfold Glue
  rw [a,b]
  by_cases ne : f = g
  · subst f; exact ⟨rfl,rfl⟩
  have adj := edge_adj reg hz bit (HullRows.pair reg.mesh hf hg ne
    (at_edge hz pair fx fy) (at_edge hz pair gx gy))
  obtain ⟨k,hk⟩ := label_at hf fx
  obtain ⟨l,hl⟩ := label_at hg gx
  obtain ⟨j,hj⟩ := label_at hf fy
  obtain ⟨i,hi⟩ := label_at hg gy
  exact ⟨hinge_velocity reg route frame (physical_label reg hf) (physical_label reg hg) adj hk hl,
    hinge_velocity reg route frame (physical_label reg hf) (physical_label reg hg) adj hj hi⟩

theorem obtain_rim (fine : Precision d p q L) (locked : (frameOf reg).Locked mask)
    (hc : c < 3) (sel : Selection reg mask c) :
    let t := fan reg mask H V
    ∃ y l, Boundary c y l ∧
      Rim d (Holonomy.pos (points d p q H)) (vel D M mask t) (lf d D M mask t)
        (ns d p q t) (l.map (fixed d)) c (fixed d y) := by
  obtain ⟨y,l,b,retained⟩ := sel
  refine ⟨y,l,b,rim reg route fine frame (upper reg route fine frame locked) hc b ?_⟩
  intro a ha v hv off other
  obtain ⟨z,hz,pair,bit⟩ := retained a ha v hv off other
  exact fixed_glue reg route frame hc (b.supported _ ha) hv hz pair bit

end
end Bridge.Chain.Cuts.FanPath
