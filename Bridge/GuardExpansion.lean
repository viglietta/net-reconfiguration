import Bridge.GuardTree
import Bridge.GuardBudget
import Bridge.ChainField

namespace Bridge.GuardExpansion
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment CanonicalTreeUnfolding RationalArea
open RationalDevelopmentCertificate SpatialDevelopmentCertificate
open SectionI SectionI.TheoremT SectionI.Fib.CT SectionI.Fib.RT SectionI.PropW
open SectionJ.Fib SectionC.DyadicBounds
open SectionJ.TheoremT (input_parent_lt hinge_sq_ne hinge_n1_pos)
open DeterministicTreeChecker (parent left right)
open Chain.Cuts (coeff rate calculate)
open GuardTree GuardBudget
noncomputable section
set_option maxHeartbeats 750000

def diff (L X : Nat → Triangle Rat) (H : Nat → Fin 3 → Rat) (t : Rat)
    (i : Nat) : Point Rat :=
  sub (sub (coeff X i) (coeff L i)) (smul t (rate L H i))

structure Local (M : Mesh) (h : List Bool) (L X : Nat → Triangle Rat)
    (H : Nat → Fin 3 → Rat) (a : Nat) (t : Rat) : Prop where
  count : (trF M h : Rat) ≤ power a
  position : ∀ i, i < trF M h → ∀ k, n1 (corner (L i) k) ≤ power a
  edge : ∀ i, i < trF M h → n1 (hingeVec L i) ≤ power a
  shape : ∀ i, i < trF M h → ∀ k, n1 (cornerZ (coeff L i) k) ≤ power a
  inverse : ∀ j, 0 < j → j < trF M h →
    n1 (TheoremT.cinv (wf (parent (trIn M h)) (left (trIn M h)) (right (trIn M h))
      (coeff L) j)) ≤ power a
  change : ∀ i, i < trF M h → n1 (rate L H i) ≤ power a
  error : ∀ i, i < trF M h → n1 (diff L X H t i) ≤ power a * (t*t)

variable {D : BinaryTarget.Data} {M : Mesh} {h : List Bool}
  {L X : Nat → Triangle Rat} {H : Nat → Fin 3 → Rat} {P : Nat → Q3}
  {a : Nat} {t : Rat}

theorem horizontal (level : H 0 1 = H 0 0) :
    let I := trIn M h
    calculate M h L H = tfield I.length (parent I) (left I) (right I) L (coeff L) (rate L H) := by
  intro I
  have zero : kappaRoot L H = 0 := by
    rw [kappaRoot,level,Rat.sub_self,Rat.zero_mul,Rat.div_def,Rat.zero_mul]
  rw [calculate,zero]
  funext i k
  apply Prod.ext <;> simp [dilate,add,smul,trF,I,Rat.div_def,Rat.add_zero]

theorem bound (valid : DeterministicTreeChecker.InputValid (trIn M h))
    (body : Unfolding (trIn M h) X)
    (place : TreeGlued (trF M h) (parent (trIn M h)) (left (trIn M h)) (right (trIn M h)) L)
    (nd : ∀ i, i < trF M h → Nondegenerate (L i))
    (origin : (X 0).a = (L 0).a) (root : hingeVec X 0 = hingeVec L 0)
    (level : H 0 1 = H 0 0)
    (localData : Local M h L X H a t) (pos : 0 < t) (d : Nat)
    (tiny : t ≤ radius (bits a + bits a + d + 10)) :
    let B := power (bits a)
    CornerBounds.Bounds (trF M h) X L (calculate M h L H) t (t*t*B) B B := by
  intro B
  let I := trIn M h
  let F := trF M h
  let p := power a
  have hp := input_parent_lt I valid
  have hr (i : Nat) (hi : i < F) : HasRatio (L i) (coeff L i) :=
    zOf_ratio _ _ _ (hinge_sq_ne _ (nd i hi))
  have hX (i : Nat) (hi : i < F) : HasRatio (X i) (coeff X i) := by
    have hn : Nondegenerate (X i) :=
      metric_nondegenerate _ _ (spatialData_valid _ _ (valid.2.1 i hi).2)
        (valid.2.1 i hi).2.1 (develops_realizes _ _ _ (body.2.1 i hi))
    exact zOf_ratio _ _ _ (hinge_sq_ne _ hn)
  have safe (i : Nat) (lo : 0 < i) (hi : i < F) :
      sq (wf (parent I) (left I) (right I) (coeff L) i) ≠ 0 := by
    have eq := hinge_recurrence _ _ _ _ _ _ place hr i lo hi
    have nz : sq (hingeVec L i) ≠ 0 := hinge_sq_ne _ (nd i hi)
    intro bad
    apply nz
    unfold wf at bad
    rw [eq,sq_cmul,bad,Rat.zero_mul]
  have ht := Rat.le_of_lt pos
  have tt := Rat.mul_nonneg ht ht
  have power0 : 0 ≤ p := power_nonneg _
  have z := zetaF_bound F (parent I) (left I) (right I) (coeff L) (rate L H) p p hp
    power0 power0 localData.inverse localData.change
  have s := zetaF_bound F (parent I) (left I) (right I) (coeff L) (diff L X H t) p (p*(t*t)) hp
    power0 (Rat.mul_nonneg power0 tt) localData.inverse localData.error
  have depth (i : Nat) (hi : i < F) : (anc (parent I) i i).length ≤ F :=
    Nat.le_trans (anc_length_le _ _ _) (Nat.le_of_lt hi)
  have hB : 0 ≤ B := power_nonneg _
  rw [horizontal level]
  refine ⟨pos,Rat.mul_nonneg tt hB,hB,hB,?_,?_,?_⟩
  · have estimate := corner_expansion F (parent I) (left I) (right I) L X
      (coeff L) (coeff X) (rate L H) (diff L X H t) hp place body.1 hr hX origin root
      (hinge_n1_pos _ (nd 0 valid.1)) t (p*p) (p*(p*(t*t))) p p p (p*(t*t)) F ht
      (fun i _ => sigma_split _ _ _ t) safe z s depth (small localData.count ht tiny)
      localData.edge localData.shape localData.change localData.error
    exact fun i hi k => Rat.le_trans (estimate i hi k)
      (error localData.count ht (Rat.le_trans tiny (radius_le_one _)))
  · exact fun i hi k => Rat.le_trans (localData.position i hi k)
      (power_mono _ _ (by unfold bits; omega))
  · have estimate := tfield_bound F (parent I) (left I) (right I) L (coeff L) (rate L H)
      hp (p*p) p p p F z depth localData.edge localData.shape localData.change
    exact fun i hi k => Rat.le_trans (estimate i hi k) (speed localData.count)

def certificate (valid : DeterministicTreeChecker.InputValid (trIn M h))
    (body : Unfolding (trIn M h) X)
    (reference : RefTreeGeometry (trIn M h) (flat D M h P) L)
    (field : FirstOrderField (trF M h) (parent (trIn M h)) (left (trIn M h))
      (right (trIn M h)) L (height D M h P) (calculate M h L (height D M h P)))
    (nd : ∀ i, i < trF M h → Nondegenerate (L i))
    (origin : (X 0).a = (L 0).a) (root : hingeVec X 0 = hingeVec L 0)
    (level : height D M h P 0 1 = height D M h P 0 0)
    (localData : Local M h L X (height D M h P) a t) (pos : 0 < t) (d : Nat)
    (tiny : t ≤ radius (bits a + bits a + d + 10)) :
    GuardTree.Certificate D M h P where
  X := X
  L := L
  U := calculate M h L (height D M h P)
  t := t
  B := power (bits a)
  a := bits a
  d := d
  actual := body
  reference := reference
  field := field
  bound := bound valid body reference.1 nd origin root level localData pos d tiny
  size := Rat.le_refl
  small := tiny

end
end Bridge.GuardExpansion
