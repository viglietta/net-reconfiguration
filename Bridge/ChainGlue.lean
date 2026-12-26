import Bridge.ChainSpokes

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter MaskPermutation
open ConvexUnfolding.SectionI TheoremT Fib.CT Fib.RT
open ConvexUnfolding.SectionJ.Labels (labelOfData edge_ends_label)
open ConvexUnfolding.BinaryTarget (faceLabels edgeLabels)
open ColumnFaces Registered Patch
open SingleCut

noncomputable section
variable {ι : Type} {d : Problem ι} {D : BinaryTarget.Data} {M : Mesh}
  {mask : List Bool} {p q L : Nat} {t : Table}

theorem distinct_corners (parsed : BinaryTarget.meshFromData D = some M)
    (route : RouteValid M mask (traversal M mask)) (i : Nat) (hi : i < trF M mask) :
    let r := labs D M mask i
    r 0 ≠ r 1 ∧ r 1 ≠ r 2 ∧ r 0 ≠ r 2 := by
  let g := stored D M mask i
  let o := (visitAt (traversal M mask) i).order
  have lim : i < (traversal M mask).length := by rwa [← trF_eq]
  have mem : g ∈ faceLabels D :=
    Strong.BodyFacets.facet_mem _ _ parsed _ (route.2.2.2.2.2.2.1 i lim).1
  obtain ⟨a,b⟩ := PropW.BodyView.facets_strict _ _ parsed _ mem
  have inj (k j : Fin 3) (e : entry g k = entry g j) : k = j := by
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hk with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | rfl | simp [entry,ids] at e; omega
  have read (k : Fin 3) : labs D M mask i k = entry g (o.index k) := by
    rw [labs,← label_exact_id parsed route _ hi,label]
    exact left_inverse (ρ:=id) (fun h => h) _
  have distinct (k j : Fin 3) (ne : k ≠ j) : labs D M mask i k ≠ labs D M mask i j := by
    intro e
    rw [read,read] at e
    have oe := congrArg o.inverse.index (inj _ _ e)
    rw [index_inverse,index_inverse] at oe
    exact ne oe
  exact ⟨distinct _ _ (by decide),distinct _ _ (by decide),distinct _ _ (by decide)⟩

variable (registered : RegisteredPatch.Body D M (Sequence.flags d) id)
include registered

theorem edge_label (e : Nat) (h : e ∈ (RegisteredPatch.patch D (Sequence.flags d) id).edges) :
    e < M.edges.length ∧
    edgeEnds (labelOfData D) M e = (registered.full.left e,registered.full.right e) := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  obtain ⟨lt,mem⟩ := registered.marked hr
  have hi : RegisteredPatch.addr D id r < M.edges.length := HullRows.index_bound registered.mesh mem
  refine ⟨hi,?_⟩
  rw [edge_ends_label D M registered.mesh _ hi]
  change (edgeLabels (faceLabels D)).getD ((edgeLabels (faceLabels D)).idxOf
      (HullRows.side id r)) (0,0) = RegisteredPatch.endpoints D (Sequence.flags d) id
        (RegisteredPatch.addr D id r)
  rw [registered.lookup hr,List.getD,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem mem),
    List.getElem_idxOf]
  simp [HullRows.side,Nat.min_eq_left (Nat.le_of_lt lt),Nat.max_eq_right (Nat.le_of_lt lt)]

theorem glued (accepted : check M mask = true) (fine : Precision d p q L)
    (hG : FieldGlued (trF M mask) (DeterministicTreeChecker.parent (trIn M mask))
      (DeterministicTreeChecker.left (trIn M mask)) (DeterministicTreeChecker.right (trIn M mask)) t.V)
    {v w : Nat} (hv : Here d v) (hw : w ∈ ns d p q t v) (kept : registered.full.kept mask v w) :
    let u := vel D M mask t
    let ℓ := lf d D M mask t
    u (ℓ v w) v = u (ℓ w v) v ∧ u (ℓ v w) w = u (ℓ w v) w := by
  obtain ⟨ne,f,hf,g,hg,diff,a,b,_⟩ := link fine hv hw
  obtain ⟨x,y⟩ := endpoints a
  obtain ⟨y',x'⟩ := endpoints b
  obtain ⟨e,mem,pair,faces⟩ := (registered.full.index mask).label f g v w
    ((face_iff _ _).mp hf) ((face_iff _ _).mp hg) diff ne x y x' y' kept
  obtain ⟨he,bit⟩ := List.mem_filter.mp mem
  obtain ⟨hi,ends⟩ := edge_label registered e he
  have ep : (v,w) = edgeEnds (labelOfData D) M e ∨ (w,v) = edgeEnds (labelOfData D) M e := by
    rw [ends]
    change Hinge.Pair (registered.full.left e) (registered.full.right e) v w at pair
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  have out := retained_glue M mask accepted (labelOfData D) t.V hG
    (distinct_corners registered.mesh (valid_of_check _ _ accepted).2) e hi bit v w ep
  change Hinge.Pair (edgeAt M e).face0 (edgeAt M e).face1
      (RegisteredPatch.num D id f) (RegisteredPatch.num D id g) at faces
  dsimp only [lf]
  rw [lookup_face _ _ _ _ hf _ _ a,lookup_face _ _ _ _ hg _ _ b]
  rcases faces with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at out
  · exact out
  · exact ⟨out.1.symm,out.2.symm⟩

end
end Bridge.Chain.Cuts
