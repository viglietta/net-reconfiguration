module

public import ConvexUnfolding.Nets.Unfoldings.ChildPlacement
public import ConvexUnfolding.Development.MaskPermutation

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Valid checker inputs have the computed opposite-sided development

The proof follows the actual canonicalPrefix computation. It does not assume
nonoverlap or checker acceptance. Thus it is usable in the forward direction
before the geometric separation obligations have been proved.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI.TheoremT

theorem canonicalPrefix_root (root : Triangle Rat) (parent : Nat → Nat)
    (left right : Nat → Fin 3) (data : Nat → MetricData) (n : Nat) :
    canonicalPrefix root parent left right data n 0 = root := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : (0 : Nat) ≠ n+1 := by omega
    simpa only [canonicalPrefix, ite_eq_right hn] using ih

/-- The prefix preserves the metric, gluing and computed hinge-side invariant. -/
theorem canonicalPrefix_sound (F : Nat) (root : Triangle Rat) (parent : Nat → Nat)
    (left right : Nat → Fin 3) (data : Nat → MetricData)
    (hroot : Realizes root (data 0))
    (hp : ∀ i, 0 < i → i < F → parent i < i)
    (hedge : ∀ i, 0 < i → i < F → left i ≠ right i)
    (hv : ∀ i, i < F → ValidMetric (data i))
    (hδ : ∀ i, i < F → (data i).delta ≠ 0)
    (hshared : ∀ i, 0 < i → i < F → ∀ q : Triangle Rat,
      Realizes q (data (parent i)) →
      sq (sub (corner q (right i)) (corner q (left i))) = (data i).s) :
    ∀ n i, i ≤ n → i < F →
      Realizes (canonicalPrefix root parent left right data n i) (data i) ∧
      (0 < i → parent i < i ∧
        (canonicalPrefix root parent left right data n i).a =
          corner (canonicalPrefix root parent left right data n (parent i)) (left i) ∧
        (canonicalPrefix root parent left right data n i).b =
          corner (canonicalPrefix root parent left right data n (parent i)) (right i) ∧
        Opposite (canonicalPrefix root parent left right data n i).a
          (canonicalPrefix root parent left right data n i).b
          (corner (canonicalPrefix root parent left right data n (parent i)) (remaining (left i) (right i)))
          (canonicalPrefix root parent left right data n i).c) := by
  intro n
  induction n with
  | zero =>
    intro i hi _
    have hi0 : i = 0 := by omega
    subst i
    exact ⟨hroot, by omega⟩
  | succ n ih =>
    intro i hi hiF
    by_cases he : i = n+1
    · subst i
      have hi0 : 0 < n+1 := by omega
      have hpi := hp (n+1) hi0 hiF
      have hpf : parent (n+1) < F := by omega
      have hm := (ih (parent (n+1)) (by omega) hpf).1
      have hc := placeChild_sound (canonicalPrefix root parent left right data n (parent (n+1)))
        (left (n+1)) (right (n+1)) (data (n+1)) (hedge _ hi0 hiF)
        (metric_nondegenerate _ _ (hv _ hpf) (hδ _ hpf) hm)
        (hv _ hiF) (hδ _ hiF) (hshared _ hi0 hiF _ hm)
      have hnew : canonicalPrefix root parent left right data (n+1) (n+1) =
          placeChild (canonicalPrefix root parent left right data n (parent (n+1)))
            (left (n+1)) (right (n+1)) (data (n+1)) := by
        simp only [canonicalPrefix, ite_eq_left rfl]
      have hold : canonicalPrefix root parent left right data (n+1) (parent (n+1)) =
          canonicalPrefix root parent left right data n (parent (n+1)) := by
        simp only [canonicalPrefix, ite_eq_right (show parent (n+1) ≠ n+1 by omega)]
      refine ⟨?_, ?_⟩
      · rw [hnew]
        exact hc.1
      · intro _
        rw [hnew, hold]
        exact ⟨hpi, rfl, rfl, hc.2.2⟩
    · have hiN : i ≤ n := by omega
      obtain ⟨hm, hgeom⟩ := ih i hiN hiF
      have hold : canonicalPrefix root parent left right data (n+1) i =
          canonicalPrefix root parent left right data n i := by
        simp only [canonicalPrefix, ite_eq_right he]
      refine ⟨?_, ?_⟩
      · rw [hold]
        exact hm
      · intro hi0
        obtain ⟨hpi, ha, hb, ho⟩ := hgeom hi0
        have holdp : canonicalPrefix root parent left right data (n+1) (parent i) =
            canonicalPrefix root parent left right data n (parent i) := by
          simp only [canonicalPrefix, ite_eq_right (show parent i ≠ n+1 by omega)]
        rw [hold, holdp]
        exact ⟨hpi, ha, hb, ho⟩

theorem canonicalLayout_sound (F : Nat) (root : Triangle Rat) (parent : Nat → Nat)
    (left right : Nat → Fin 3) (data : Nat → MetricData)
    (hroot : Realizes root (data 0))
    (hp : ∀ i, 0 < i → i < F → parent i < i)
    (hedge : ∀ i, 0 < i → i < F → left i ≠ right i)
    (hv : ∀ i, i < F → ValidMetric (data i))
    (hδ : ∀ i, i < F → (data i).delta ≠ 0)
    (hshared : ∀ i, 0 < i → i < F → ∀ q : Triangle Rat,
      Realizes q (data (parent i)) →
      sq (sub (corner q (right i)) (corner q (left i))) = (data i).s) :
    TreeGlued F parent left right (canonicalLayout F root parent left right data) ∧
      (∀ i, i < F → Realizes (canonicalLayout F root parent left right data i) (data i)) ∧
      HingeOpposite F parent left right (canonicalLayout F root parent left right data) := by
  have h := canonicalPrefix_sound F root parent left right data hroot hp hedge hv hδ hshared (F-1)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi0 hiF
    obtain ⟨hpi, ha, hb, _⟩ := (h i (by omega) hiF).2 hi0
    exact ⟨hpi, ha, hb⟩
  · intro i hiF
    exact (h i (by omega) hiF).1
  · intro i hi0 hiF
    exact ((h i (by omega) hiF).2 hi0).2.2.2

/-- The computed root is the explicit rational physical root, on every input. -/
theorem candidate_root (input : DeterministicTreeChecker.Input) :
    DeterministicTreeChecker.candidate input 0 =
      spatialRoot (DeterministicTreeChecker.face input 0) (DeterministicTreeChecker.area input 0) :=
  canonicalPrefix_root _ _ _ _ _ _

/-- Input validity alone suffices for the computed unfolding; nonoverlap is not assumed. -/
theorem candidate_unfolding_of_valid (input : DeterministicTreeChecker.Input)
    (hv : DeterministicTreeChecker.InputValid input) :
    Unfolding input (DeterministicTreeChecker.candidate input) := by
  let d := fun i => spatialData (DeterministicTreeChecker.face input i) (DeterministicTreeChecker.area input i)
  have hvalid : ∀ i, i < input.length → ValidMetric (d i) := fun i hi =>
    spatialData_valid _ _ (hv.2.1 i hi).2
  have hdelta : ∀ i, i < input.length → (d i).delta ≠ 0 := fun i hi =>
    (hv.2.1 i hi).2.1
  have hroot : Realizes
      (spatialRoot (DeterministicTreeChecker.face input 0) (DeterministicTreeChecker.area input 0)) (d 0) :=
    spatialRoot_realizes _ _ (hv.2.1 0 hv.1).2
  have hshared : ∀ i, 0 < i → i < input.length → ∀ q : Triangle Rat,
      Realizes q (d (DeterministicTreeChecker.parent input i)) →
      sq (sub (corner q (DeterministicTreeChecker.right input i))
        (corner q (DeterministicTreeChecker.left input i))) = (d i).s := by
    intro i hi0 hi q hq
    have hc := develops_corners q _ (DeterministicTreeChecker.realizes_develops q _ _ hq)
      (DeterministicTreeChecker.right input i) (DeterministicTreeChecker.left input i)
    rw [embed_self] at hc
    obtain ⟨_, _, ha, hb⟩ := hv.2.2 i hi0 hi
    change _ = RationalArea.sq3 (RationalArea.sub3
      (DeterministicTreeChecker.face input i).b (DeterministicTreeChecker.face input i).a)
    rw [hb, ha]
    exact hc
  obtain ⟨ht, hm, ho⟩ := canonicalLayout_sound input.length _
    (DeterministicTreeChecker.parent input) (DeterministicTreeChecker.left input)
    (DeterministicTreeChecker.right input) d hroot
    (fun i hi0 hi => (hv.2.2 i hi0 hi).1)
    (fun i hi0 hi => (hv.2.2 i hi0 hi).2.1) hvalid hdelta hshared
  refine ⟨ht, ?_, ho⟩
  intro i hi
  exact DeterministicTreeChecker.realizes_develops _ _ _ (hm i hi)

end ConvexUnfolding.SectionJ.Development

#print axioms ConvexUnfolding.SectionJ.Development.canonicalLayout_sound
#print axioms ConvexUnfolding.SectionJ.Development.candidate_root
#print axioms ConvexUnfolding.SectionJ.Development.candidate_unfolding_of_valid
