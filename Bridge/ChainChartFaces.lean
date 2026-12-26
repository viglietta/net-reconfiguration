import Bridge.ChainField
import ConvexUnfolding.Nets.Heights.Nondegenerate

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SectionI TheoremT Fib.CT Fib.RT
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh (F0)
open ConvexUnfolding.BinaryTarget (Data faceLabels)
open Patch Registered ColumnFaces SingleCut
open Lean.Grind

noncomputable section
variable {ι : Type} {d : Problem ι} {p q L : Nat} {D : Data} {M : Mesh} {mask : List Bool}

private theorem third (flags : List Bool) (f : Column.Triangle) (hf : f ∈ faces flags) :
    3 ≤ f.2.2 := by
  have tail (last z : Nat) (hl : 3 ≤ last) (hz : 3 ≤ z)
      (h : f ∈ series last z flags) : 3 ≤ f.2.2 := by
    clear hf
    induction flags generalizing last z with
    | nil =>
      have : f = (0,1,last) := by simpa [series] using h
      rw [this]
      exact hl
    | cons b bs ih =>
      rw [series,List.mem_append] at h
      rcases h with block|rest
      · cases b <;> simp only [ColumnFaces.block,ite_true,Bool.false_eq_true,ite_false,
          List.mem_cons,List.not_mem_nil] at block <;> grind only
      · exact ih _ _ hz (by split <;> omega) rest
  rw [faces,List.mem_append] at hf
  rcases hf with h|h
  · simp only [List.mem_cons,List.not_mem_nil] at h; grind only
  · exact tail 3 4 (by decide) (by decide) h

theorem all_patch (fine : Precision d p q L) (f : Column.Triangle)
    (hf : f ∈ faces (Sequence.flags d)) :
    ccw (triangle (vertex d p q) f) := by
  have low := third _ _ hf
  have hi := (coherent _).below f ((face_iff _ _).mp hf) f.2.2 (.inr (.inr rfl))
  rw [Column.size] at hi
  have count := Sequence.flags_count d
  obtain ⟨s,eq⟩ := Sequence.cover d f.2.2 (by omega) (by omega)
  have mem : s ∈ Sequence.order d := by
    rcases List.mem_cons.mp (Sequence.listed d s) with rfl|m
    · rw [Sequence.left] at eq; omega
    rcases List.mem_cons.mp m with rfl|m
    · rw [Sequence.right] at eq; omega
    · exact m
  obtain ⟨ts,_,star,_,_,images⟩ := indexed d fine s mem
  rw [eq] at star
  apply positive_star d fine s mem
  rw [← images]
  exact List.mem_map_of_mem ((star f).mp ⟨hf,.inr (.inr rfl)⟩)

theorem exterior (j : Nat) (hj : j < 1797) :
    let f := F0 j
    orient (Fib.G4.pt f.1) (Fib.G4.pt f.2.1) (Fib.G4.pt f.2.2) ≠ 0 := by
  intro f
  have ok : Ext.faceOK j f = true := Ext.faceOK_at j hj
  unfold Ext.faceOK at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨a,b⟩,c⟩,h⟩ := ok
  split at h
  · exact Rat.ne_of_gt (Ext.fpPt_det_pos _ _ _ a b c (of_decide_eq_true h))
  · have neg := Ext.fpPt_det_neg _ _ _ a b c (of_decide_eq_true h)
    change 0 < -orient (Fib.G4.pt f.1) (Fib.G4.pt f.2.1) (Fib.G4.pt f.2.2) at neg
    grind only

private theorem member (parsed : BinaryTarget.meshFromData D = some M)
    (route : RouteValid M mask (traversal M mask))
    (i : Nat) (hi : i < trF M mask) (x : Nat)
    (inc : BinaryTarget.containsVertex (stored D M mask i) x = true) :
    ∃ k, labs D M mask i k = x := by
  rw [BinaryTarget.containsVertex,decide_eq_true_iff] at inc
  have h : ∃ j, entry (stored D M mask i) j = x := by
    rcases inc with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨j,e⟩ := h
  let o := (visitAt (traversal M mask) i).order
  refine ⟨o.inverse.index j,?_⟩
  have h0 (v : Nat) : undo id v = v := left_inverse (ρ:=id) (fun a => a) _
  rw [labs,← label_exact_id parsed route i hi,label,h0,raw,
    show o.index (o.inverse.index j) = j from inverse_index _ _,e]

private theorem nondeg (f : Nat → Point Rat) (i j k : Fin 3)
    (v : Fin 3 → Nat)
    (h : orient (f (v i)) (f (v j)) (f (v k)) ≠ 0) :
    orient (f (v 0)) (f (v 1)) (f (v 2)) ≠ 0 := by
  have cases3 (r : Fin 3) : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
    rcases cases3 k with rfl|rfl|rfl <;> unfold orient at h ⊢ <;> grind only

theorem chart_nondegenerate (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (route : RouteValid M mask (traversal M mask)) (fine : Precision d p q L)
    (H : Nat → Rat) (t : Table) (i : Nat) (hi : i < trF M mask) :
    Nondegenerate (Holonomy.tri (pt d p q (chart d H t)) (labs D M mask) i) := by
  let P := pt d p q (chart d H t)
  let r := labs D M mask i
  have lim : i < (traversal M mask).length := by rwa [← trF_eq]
  have mem : stored D M mask i ∈ faceLabels D :=
    Strong.BodyFacets.facet_mem _ _ reg.mesh _ (route.2.2.2.2.2.2.1 i lim).1
  have get (f : Column.Triangle) (σ : Nat → Nat)
      (eq : HullRows.stamp σ f = stored D M mask i)
      (pos : orient (Holonomy.pos P (σ f.1)) (Holonomy.pos P (σ f.2.1))
        (Holonomy.pos P (σ f.2.2)) ≠ 0) :
      Nondegenerate (Holonomy.tri P (labs D M mask) i) := by
    have seen (a : Nat) (ha : Column.corner f a) : ∃ k, r k = σ a := by
      apply member reg.mesh route i hi
      rw [← eq]
      exact HullRows.stamped _ ha
    obtain ⟨a,x⟩ := seen f.1 (.inl rfl)
    obtain ⟨b,y⟩ := seen f.2.1 (.inr (.inl rfl))
    obtain ⟨c,z⟩ := seen f.2.2 (.inr (.inr rfl))
    rw [← x,← y,← z] at pos
    exact nondeg (Holonomy.pos P) a b c r pos
  rcases List.mem_append.mp (reg.labels.subset mem) with patch|outer
  · obtain ⟨f,hf,e⟩ := List.mem_map.mp patch
    apply get f id e
    have bound (a : Nat) (h : Column.corner f a) : a < 3+Padded.count d := by
      have hi := (coherent _).below f ((face_iff _ _).mp hf) a h
      rw [Column.size] at hi
      have := Sequence.flags_count d
      omega
    simp only [id_eq,Holonomy.pos,P,pt,positions,
      ite_eq_left (bound f.1 (.inl rfl)),ite_eq_left (bound f.2.1 (.inr (.inl rfl))),
      ite_eq_left (bound f.2.2 (.inr (.inr rfl)))]
    exact Rat.ne_of_gt (all_patch fine f hf)
  · obtain ⟨j,hj,e⟩ := List.mem_map.mp outer
    apply get (F0 j) (fixed d) e
    unfold P
    rw [fixed_projection,fixed_projection,fixed_projection]
    exact exterior j (List.mem_range.mp hj)

end
end Bridge.Chain.Cuts
