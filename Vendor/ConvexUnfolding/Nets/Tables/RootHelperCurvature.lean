module
public import ConvexUnfolding.Nets.Tables.RootHelperPairs
public import ConvexUnfolding.Nets.Tables.H1ActualCurvature
public import ConvexUnfolding.Nets.Fibers.H2Assembly

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Nonnegative curvature in the actual three root-guard star sums

The source-height perturbation is included in the certified template
interval. The two orientation signs for the reflected guards cancel.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.RootHelpers
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.SectionC.FixedGuardData (guardVertex)
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.H1Cert (guardSpec guardOff templateFaces)
open ConvexUnfolding.SectionI.HGT (qsum)
open ConvexUnfolding.SectionI.Interface (W srcN)
open ConvexUnfolding.SectionJ.Registered

def localFace (i : Nat) := templateFaces.getD i (0,0,0)
def physicalLabel (N j i : Nat) := sourceShift N (guardVertex (guardSpec j) i)

def guardGradient (N j : Nat) (o : Output) (q : Nat) : Q2 :=
  gradient (fun i => refP o (physicalLabel N j i)) (fun i => refH o (physicalLabel N j i))
    (localFace (q-guardOff j))

theorem qsum_of_perm {l l' : List Rat} (h : l.Perm l') : qsum l=qsum l' := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [qsum_cons',qsum_cons',ih]
  | swap => simp only [qsum_cons']; grind
  | trans _ _ h1 h2 => exact h1.trans h2

theorem gramCycle_perm (G : Nat → Q2) {xs ys : List (Nat × Nat)} (h : xs.Perm ys) :
    gramCycle G xs=gramCycle G ys := by
  unfold gramCycle
  rw [qsum_of_perm (h.map (fun p => det2 (G p.1) (G p.2)))]

theorem cycPairs_map {α β : Type} (f : α → β) (l : List α) :
    cycPairs (l.map f)=(cycPairs l).map (fun p => (f p.1,f p.2)) := by
  have h : rot1 (l.map f)=(rot1 l).map f := by cases l <;> simp [rot1]
  simp only [cycPairs,h,List.zip_map]
  apply List.map_congr_left
  intro p _
  cases p
  rfl

theorem signed_star (N j z : Nat) (hj : j<3) (hl : 3≤z) (hu : z<71) (o : Output) :
    let label := physicalLabel N j
    let K := starCurv (fun i => refP o (label i)) (h1Star z) (fun i => refH o (label i))
    gramCycle (guardGradient N j o) (fixedPairs (guardVertex (guardSpec j) z)) =
      if j=0 then K else -K := by
  intro label K
  rw [gramCycle_perm _ (helper_pairs hj hl hu)]
  let g := fun i => gradient (fun i => refP o (label i)) (fun i => refH o (label i)) (localFace i)
  let pairs := cycPairs (h1StarIndices.getD z [])
  have hK : K=gramCycle g pairs := by
    simp only [K,starCurv,curvB,h1Star,cycPairs_map,List.map_map,gramCycle,pairs,g,localFace,Function.comp_def]
  rw [hK]
  have hgrad (i : Nat) : guardGradient N j o (guardOff j+i)=g i := by
    simp only [guardGradient,g,label,Nat.add_sub_cancel_left]
  by_cases h : j=0
  · subst j
    simp only [gramCycle,List.map_map,Function.comp_def,toGlobalPair,ite_true,hgrad,pairs]
  · simp only [gramCycle,List.map_map,Function.comp_def,toGlobalPair,h,ite_false,hgrad,pairs]
    let G := fun p : Nat × Nat => det2 (g p.1) (g p.2)
    let ps := cycPairs (h1StarIndices.getD z [])
    have he : ps.map (fun p => det2 (g p.2) (g p.1))=ps.map (fun p => (-1:Rat)*G p) := by
      apply List.map_congr_left
      intro p _
      simp only [G,det2]; grind
    change qsum (ps.map (fun p => det2 (g p.2) (g p.1)))/2 = -(qsum (ps.map G)/2)
    rw [he,qsum_map_smul]
    grind

set_option maxRecDepth 20000
theorem lower_template_positive {z : Nat} (hl : 3≤z) (hu : z<71) :
    0<h1CurvLower z := by
  have h : (List.range' 3 68).all (fun i => decide (0<h1CurvLower i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h z (List.mem_range'.mpr ⟨z-3,by omega,by simp; omega⟩))

theorem det_sign (j : Nat) (hj : j<3) :
    if j=0 then 0≤(det2 (h1GuardU j) (h1GuardV j))⁻¹ else
      (det2 (h1GuardU j) (h1GuardV j))⁻¹≤0 := by
  have h : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases h with rfl|rfl|rfl <;> decide +kernel

theorem actual_helper_sum_nonneg (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : Output) (href : Con.reference H x=some o)
    (j z : Nat) (hj : j<3) (hl : 3≤z) (hu : z<71) :
    0≤gramCycle (guardGradient (srcN x) j o) (fixedPairs (guardVertex (guardSpec j) z)) := by
  rw [signed_star _ _ _ hj hl hu o]
  obtain ⟨k,hlo,_,hcur⟩ := h1_actual_guard_curvature H x src hx o href j z (by omega) hl hu
  rw [show starCurv (fun i => refP o (physicalLabel (srcN x) j i)) (h1Star z)
      (fun i => refH o (physicalLabel (srcN x) j i)) = _ from hcur]
  have hk := Rat.le_trans (Rat.le_of_lt (lower_template_positive hl hu)) hlo
  let r := (h1GuardSign j : Rat)*h1GuardRho j (inputParameters x)
  have hrr := Rat.mul_nonneg (Fib.Asm.sqr_nonneg r) hk
  have hd := det_sign j hj
  by_cases hj0 : j=0
  · simp only [hj0,ite_true] at hd ⊢
    exact Rat.mul_nonneg hd (by simpa only [r,hj0] using hrr)
  · simp only [hj0,ite_false] at hd ⊢
    have h := Rat.mul_le_mul_of_nonneg_right hd hrr
    dsimp only [r] at h
    grind

#print axioms actual_helper_sum_nonneg
end ConvexUnfolding.SectionK.RootHelpers
