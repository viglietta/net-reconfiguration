import RouteLocalOrder
import ConvexUnfolding.Nets.Strong.MeshGlue

namespace NetSpace.LocalRigidity
open Lean.Grind Std ConvexUnfolding
open TriangleSemantics RationalTreeDevelopment MaskAdapter MaskPermutation SectionI.Strong
open ClosedContact StrongTreeChecker MeshGlue

variable {K : Type u} [Field K]

private theorem sum_same (o : Order) (w : Fin 3 → K) :
    w (o.index 0) + w (o.index 1) + w (o.index 2) = w 0 + w 1 + w 2 := by
  cases o <;> simp [Order.index,Order.first,Order.second,Order.third] <;> grind

private theorem combo_same (o : Order) (t : Triangle K) (w : Fin 3 → K) :
    combination (permute o t) (w (o.index 0)) (w (o.index 1)) (w (o.index 2)) =
    combination t (w 0) (w 1) (w 2) :=
  Prod.ext (sum_same o (fun i => w i * (corner t i).1)) (sum_same o (fun i => w i * (corner t i).2))

variable [LE K]

private theorem hull_weights (s : Triangle K) (g : Fin 3 → Bool) (x : Point K) :
    InHull s g x ↔ ∃ w : Fin 3 → K, (∀ k, 0 ≤ w k) ∧ w 0 + w 1 + w 2 = 1 ∧
      x = combination s (w 0) (w 1) (w 2) ∧ ∀ k, g k = false → w k = 0 := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,total,loc,supp⟩
    refine ⟨fun k => pick k a b c,?_,total,loc,supp⟩
    intro k
    rcases MaskPermutation.fin3_cases k with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  · rintro ⟨w,nn,total,loc,supp⟩
    refine ⟨_,_,_,nn 0,nn 1,nn 2,total,loc,?_⟩
    intro k h
    rcases MaskPermutation.fin3_cases k with rfl | rfl | rfl <;> exact supp _ h

private theorem reindex (o : Order) (s : Triangle K) (g : Fin 3 → Bool) (x : Point K)
    (h : InHull s g x) : InHull (permute o s) (fun k => g (o.index k)) x := by
  obtain ⟨w,nn,total,loc,supp⟩ := (hull_weights _ _ _).mp h
  exact (hull_weights _ _ _).mpr ⟨fun k => w (o.index k),fun _ => nn _,
    (sum_same _ _).trans total,loc.trans (combo_same o s w).symm,fun _ => supp _⟩

theorem hull_permute (o : Order) (s : Triangle K) (g : Fin 3 → Bool) (x : Point K) :
    InHull (permute o s) (fun k => g (o.index k)) x ↔ InHull s g x := by
  refine ⟨fun h => ?_,reindex o s g x⟩
  simpa only [permute_inverse,inverse_index] using reindex o.inverse _ _ _ h

private theorem closed_permute (o : Order) (s : Triangle K) (x : Point K) :
    Closed (permute o s) x ↔ Closed s x := by
  simpa [InHull,Closed] using hull_permute o s (fun _ => true) x

theorem glued_permute (o p : Order) (s t : Triangle K) (g : Fin 3 → Bool) :
    ContactGlued (permute o s) (permute p t) (fun k => g (o.index k)) ↔ ContactGlued s t g := by
  unfold ContactGlued
  simp only [closed_permute,hull_permute]

theorem ordered_contact {m : Mesh} {mask : List Bool} {z : List Visit}
    (hm : MeshValid m) (hr : RouteValid m mask z) (q : Nat → Triangle K) :
    StrongContact (records m z) (orderedLayout z q) ↔
      ∀ i j, i < m.faces.length → j < m.faces.length → i ≠ j →
        ContactGlued (q i) (q j) (fun k => meshGlueB m mask i j k.val) := by
  unfold StrongContact
  apply ordered_forall hr
  intro i j hi hj
  have eq := funext fun k => glueMask_eq_uf m mask z hm hr i j k hi hj
  rw [eq]
  exact glued_permute (visitAt z i).order (visitAt z j).order _ _
    (fun k => meshGlueB m mask (visitAt z i).source (visitAt z j).source k.val)

end NetSpace.LocalRigidity
