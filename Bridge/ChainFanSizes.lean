import Bridge.ChainFanGlue

namespace Bridge.Chain.Cuts.FanPath
open ConvexUnfolding MaskAdapter SectionI SectionI.Fib SectionI.Fib.CT
open TriangleSemantics SingleCut Patch ColumnFaces
open BinaryTarget (Data FacetLabel faceLabels containsVertex)

noncomputable section
set_option maxHeartbeats 600000
variable {ι : Type} {d : Problem ι} {x y z w c p q L : Nat} {D : Data} {M : Mesh}
    {mask : List Bool} {H : Nat → Rat} {V : Nat → Fin 3 → Point Rat}
    (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (route : RouteValid M mask (traversal M mask))
    (fine : Precision d p q L)

def size (d : Problem ι) := 901 + Padded.count d

theorem count_le {l : List Nat} (nd : l.Nodup) {n : Nat} (low : ∀ i ∈ l, i < n) :
    l.length ≤ n := by
  have sub : l ⊆ List.range n := fun _ hi => List.mem_range.mpr (low _ hi)
  simpa only [List.length_range] using nd.length_le_of_subset sub

include reg

theorem named_index (h : named D M mask x y z) :
    x < (BinaryTarget.points D).length ∧ y < (BinaryTarget.points D).length := by
  obtain ⟨f,hf,_,a,b⟩ := h
  obtain ⟨u,v,t⟩ := Strong.BodyFacets.label_bounds D M reg.mesh f hf
  rw [containsVertex,decide_eq_true_iff] at a b
  omega

theorem point_size (h : x < (BinaryTarget.points D).length) : x < size d := by
  have hi := GuardReady.length_bound reg x h
  rwa [HullLabels.vertices,ColumnFaces.number,Sequence.flags_count] at hi

theorem patch_named {f : Column.Triangle} (h : f ∈ faces (Sequence.flags d))
    (e : dart f x y) : named D M mask x y (lf d D M mask (fan reg mask H V) x y) := by
  rw [lf,lookup_face _ _ _ _ h _ _ e]
  obtain ⟨a,b⟩ := endpoints e
  exact ⟨_,reg.labelled ((face_iff _ _).mp h),rfl,HullRows.stamped id a,HullRows.stamped id b⟩

include fine

theorem names (hc : c < 3) (hx : node c x)
    (m : w ∈ ns d p q (fan reg mask H V) (fixed d x)) :
    let ℓ := lf d D M mask (fan reg mask H V)
    named D M mask (fixed d x) w (ℓ (fixed d x) w) ∧ named D M mask w (fixed d x) (ℓ w (fixed d x)) := by
  by_cases hw : Here d w
  · have yes := (mixed reg fine hc hx hw).mp m
    obtain ⟨_,f,hf,g,hg,_,u,v,_⟩ := link fine hw yes
    exact ⟨patch_named reg hg v,patch_named reg hf u⟩
  · have eq : ∃ y, fixed d y = w := by
      rw [here_iff] at hw
      by_cases small : w < 3
      · exact ⟨w,fixed_small d small⟩
      · refine ⟨w-Padded.count d,?_⟩
        rw [fixed_value,ite_eq_right (by omega : ¬ w-Padded.count d < 3)]
        omega
    obtain ⟨y,rfl⟩ := eq
    obtain ⟨a,b⟩ := fixed_incidence hc hx ((same reg _ _).mp m)
    exact ⟨named_fixed reg a,named_fixed reg b⟩

theorem spokes (hc : c < 3) (hx : node c x) :
    (ns d p q (fan reg mask H V) (fixed d x)).length ≤ size d := by
  apply count_le (rotation reg hc hx).1
  intro i m
  exact point_size reg (named_index reg (names reg fine hc hx m).1).2

include route

theorem limits (hc : c < 3) (hx : node c x)
    (m : w ∈ ns d p q (fan reg mask H V) (fixed d x)) :
    let ℓ := lf d D M mask (fan reg mask H V)
    fixed d x < (BinaryTarget.points D).length ∧ w < (BinaryTarget.points D).length ∧
    ℓ (fixed d x) w < trF M mask ∧ ℓ w (fixed d x) < trF M mask := by
  obtain ⟨e,f⟩ := names reg fine hc hx m
  obtain ⟨i,j⟩ := named_index reg e
  exact ⟨i,j,named_bound reg route e,named_bound reg route f⟩

end
end Bridge.Chain.Cuts.FanPath
