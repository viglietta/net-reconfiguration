import Bridge.Contact
import Bridge.Net
import ConvexUnfolding.Nets.Strong.StrictCert

namespace Bridge.Opening
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI.Strong ConvexUnfolding.SectionI.Strong.StrictCert
open ConvexUnfolding.SectionI.Strong.MeshGlue ConvexUnfolding.SectionI.PropW
open SingleCut

def Positive (v : Rat) : Prop := 0 < v ∨ ∃ t : Rat, 0 < t ∧ Nonempty (Shift.Comparison (v/t))

theorem positive {v : Rat} (e : Positive v) : 0 < v := by
  rcases e with h|z
  · exact h
  · obtain ⟨t,ht,⟨c⟩⟩ := z
    have hp := Rat.mul_pos c.pos ht
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt ht)] at hp

def PairTest (s t : Triangle Rat) (g : Fin 3 → Bool) : Prop :=
  ∃ E o : Point Rat, E ≠ (0,0) ∧
    (∀ k, side E o (corner s k) = 0 ∨ Positive (-side E o (corner s k))) ∧
    (∀ k, Positive (side E o (corner t k)) ∨
      (side E o (corner t k) = 0 ∧ ∃ l, g l = true ∧ corner s l = corner t k))

theorem separate {s t : Triangle Rat} {g : Fin 3 → Bool} (pair : PairTest s t g) :
    ∃ E o : Point Rat, E ≠ (0,0) ∧ GlueCert E o s t g := by
  obtain ⟨E,o,nz,first,second⟩ := pair
  refine ⟨E,o,nz,?_,?_,?_⟩
  · intro k
    rcases first k with e|p
    · rw [e]; exact Rat.le_refl
    · have := positive p
      grind only
  · intro k
    rcases second k with p|⟨e,_⟩
    · exact Rat.le_of_lt (positive p)
    · rw [e]; exact Rat.le_refl
  · intro k eq
    rcases second k with p|⟨_,l⟩
    · exact (Rat.ne_of_gt (positive p) eq).elim
    · exact l

def Layout (M : Mesh) (h : List Bool) : Prop :=
  RouteValid M h (traversal M h) ∧
  ∃ q : Nat → Triangle Rat, MaskGlued M h q ∧
    (∀ i, i < M.faces.length → Develops (q i) (faceAt M i).triangle) ∧
    (∀ i j, i < M.faces.length → j < M.faces.length → i ≠ j →
      PairTest (q i) (q j) (fun k => meshGlueB M h i j k.val))

theorem strict {bits : Complexity.Word} {M : Mesh} {m : Nat} {a : Masks.Mask m}
    (parse : BinaryTarget.parseMesh bits = some M)
    (data : Layout M (hinges a)) : Net Rat .strict bits a := by
  obtain ⟨route,q,glue,metric,pairs⟩ := data
  have mesh := BinaryTarget.parseMesh_valid _ _ parse
  apply (net_iff Rat _ _ _).mp
  simp only [valid,StrongTarget.accepts,parse]
  apply strong_check_of_certs M _ mesh route q glue metric id (fun _ _ _ _ _ => rfl)
    (fun _ _ e => e)
  intro i j hi hj ne
  obtain ⟨E,o,nz,cert⟩ := separate (pairs i j hi hj ne)
  exact ⟨E,o,nz,HingeContact.develop_nondegenerate M mesh _ _ hi (metric i hi),
    HingeContact.develop_nondegenerate M mesh _ _ hj (metric j hj),cert⟩

end Bridge.Opening
