import Bridge.ChainUpperStep

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment CanonicalTreeUnfolding ConnectedDevelopment
open SectionI SectionI.TheoremT SectionI.Fib
open SectionH.CountingExterior.ExteriorMesh
open GuardOrder (label)
open SingleCut HullRows

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
variable {ι : Type} {d : Problem ι} {D : BinaryTarget.Data} {M : Mesh}
    {p q L i j x y z c : Nat} {mask : List Bool} {H : Nat → Rat}
    {X Lay : Nat → Triangle Rat} {V : Nat → Fin 3 → Point Rat} {s B : Rat}

theorem port_position (flags : List Bool) (hc : c < 3) :
    let z := portIdx c
    (I0 z).1 < 561 ∧
      ∃ f ∈ ColumnFaces.faces flags, f.1 < 3 ∧ f.2.1 < 3 ∧
        Column.corner f (E0 z).1 ∧ Column.corner f (E0 z).2 ∧
        DF.dirIn (F0 (I0 z).1) f.2.1 f.1 = true := by
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hc' with rfl|rfl|rfl
  · exact ⟨by decide +kernel,_,ColumnFaces.last flags,show 0<3 by decide,show 1<3 by decide,
      .inl rfl,.inr (.inl rfl),show DF.dirIn (F0 (I0 (portIdx 0)).1) 1 0 = true by decide +kernel⟩
  · exact ⟨by decide +kernel,(1,2,3),by simp [ColumnFaces.faces],by decide,by decide,
      .inl rfl,.inr (.inl rfl),by decide +kernel⟩
  · exact ⟨by decide +kernel,(2,0,3),by simp [ColumnFaces.faces],by decide,by decide,
      .inr (.inl rfl),.inl rfl,by decide +kernel⟩

variable (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (route : RouteValid M mask (traversal M mask)) (fine : Precision d p q L)
    (frame : InFrame d D M mask p q H X Lay V s B)
include reg fine

theorem first_directed (H : Nat → Rat) {f : Column.Triangle} (hf : f ∈ ColumnFaces.faces (Sequence.flags d)) :
    Directed D (points d p q H) (RegisteredPatch.num D id f) f.1 f.2.1 := by
  obtain ⟨o,digits⟩ := reorders reg
  have mem := (ColumnFaces.face_iff _ _).mp hf
  have name := (digits f mem).2
  refine ⟨(o f).index 0,(o f).index 1,order_ne _ (by decide),name 0,name 1,?_⟩
  rw [← index_remaining _ _ _ (by decide),name]
  change 0 < orient (GuardTransfer.xy (points d p q H) (Patch.ids f 0))
    (GuardTransfer.xy (points d p q H) (Patch.ids f 1))
    (GuardTransfer.xy (points d p q H) (Patch.ids f 2))
  rw [inside d p q H mem,inside d p q H mem,inside d p q H mem]
  exact sketch_ccw fine mem

include route frame

theorem upper_seed (hc : c < 3) (bit : mask.getD (reg.join.edge (portIdx c)) false = true) :
    Placed D M mask (points d p q H) Lay (reg.join.face (I0 (portIdx c)).1) := by
  obtain ⟨hi,f,hf,a,b,x,y,dir⟩ := port_position (Sequence.flags d) hc
  have mem := (ColumnFaces.face_iff _ _).mp hf
  have hz := (E0_port c hc).2
  obtain ⟨bound,hit,_⟩ := inc_spec _ hz
  have left := first_directed reg fine H hf
  have right := upper_directed reg p q H hi dir
  rw [fixed_small d a,fixed_small d b] at right
  have swap : HullRows.side (RegisteredPatch.fixed (Sequence.flags d) id) (E0 (portIdx c)) =
      HullRows.side id (E0 (portIdx c)) := by
    rw [(E0_port c hc).1]
    have hc' : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hc' with rfl|rfl|rfl <;> rfl
  have line : carries (stamp id f) (HullRows.side (RegisteredPatch.fixed (Sequence.flags d) id)
      (E0 (portIdx c))) := by
    rw [swap]
    exact sorted reg.inj (RegisteredPatch.ordered _ hz) x y
  have meet := pair reg.mesh (reg.labelled mem) (reg.external _ bound) (reg.separated mem bound)
    line (reg.carries_edge hz hit)
  have adj := edge_adj reg hz bit meet
  exact step_placed reg route frame adj (ExteriorRoute.face_bound reg.join reg.attachment _ bound)
    left right (placed_column reg route frame _ (List.mem_map_of_mem hf))

theorem upper (locked : (frameOf reg).Locked mask) : Upper reg mask p q H Lay := by
  have all := Deck.propagate reg.join reg.ports route locked
    (Placed D M mask (points d p q H) Lay) (placed_column reg route frame)
    (fun _ hc => upper_seed reg route fine frame hc)
    (fun _ hz => upper_step reg route frame hz)
  intro i hi
  exact (placed_iff reg route _ _ (ExteriorRoute.face_bound reg.join reg.attachment i
    (by omega))).mp (all i hi)

end
end Bridge.Chain.Cuts
