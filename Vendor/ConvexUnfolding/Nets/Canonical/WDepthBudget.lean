module

public import ConvexUnfolding.Nets.PropW.Perturb
public import ConvexUnfolding.Nets.Canonical.FieldWitness

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Propagating height errors along the ancestors of a W face

Each tree face carries its own bound. A step enlarges only the budget of its
child. This keeps the number of amplifications proportional to the number of
ancestors, including for tables with long breadth-first traversal lists.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionC.DyadicBounds

noncomputable section

def wCap (dep : Nat → Nat) (g : Nat) : Rat := power (5000+150*min 98 (dep g))

def wInCap (dep : Nat → Nat) (s : Step) : Rat :=
  if sG s=sF s then 0 else wCap dep (sF s)

def wBoundStep (fc : Nat → Tri3) (dep : Nat → Nat) (s : Step) : Bool :=
  let u := uS fc s
  let v := vS fc s
  let d := pdet u v
  let P := power 800
  decide (u.1.abs≤P ∧ u.2.abs≤P ∧ v.1.abs≤P ∧ v.2.abs≤P ∧
    1≤psq u ∧ 1≤d.abs ∧ d.abs≤2*(P*P) ∧
    n1 u≤P ∧ n1 (zS0 fc s)≤power 142 ∧
    cid fc (sG s) (sKa s)<946 ∧ cid fc (sG s) (sKb s)<946 ∧ cid fc (sG s) (sKc s)<946 ∧
    (1+2*power 142)*wInCap dep s+power 4100*P≤wCap dep (sG s))

theorem w_cap_le (dep : Nat → Nat) (g : Nat) : wCap dep g≤power 20000 := by
  apply power_mono
  have := Nat.min_le_left 98 (dep g)
  omega

private theorem w_cap_in_nonneg (dep : Nat → Nat) (s : Step) : 0≤wInCap dep s := by
  unfold wInCap wCap
  split
  · exact Rat.le_refl
  · exact power_nonneg _

theorem w_depth_step (fc : Nat → Tri3) (dep : Nat → Nat) (zf : Step → Point Rat)
    (U : Nat → Nat → Point Rat) (ε : Rat) (s : Step) (hε : 0≤ε)
    (hb : wBoundStep fc dep s=true) (hz : n1 (zf s)≤power 4100*ε)
    (hU : ∀ f k, n1 (U f k)≤wCap dep f*ε) :
    ∀ f k, n1 (runStep fc zf U s f k)≤wCap dep f*ε := by
  have hb' := of_decide_eq_true hb
  obtain ⟨_,_,_,_,_,_,_,hu,hz0,_,_,_,hcap⟩ := hb'
  let M := wInCap dep s*ε
  have hA : n1 (hingeA U s)≤M := by
    unfold hingeA M wInCap
    split
    · simp only [n1_zero_pt,Rat.zero_mul,Rat.le_refl]
    · exact hU _ _
  have hB : n1 (hingeB U s)≤M := by
    unfold hingeB M wInCap
    split
    · simp only [n1_zero_pt,Rat.zero_mul,Rat.le_refl]
    · exact hU _ _
  have h1 := mul_le_mul4 _ _ _ _ (n1_nonneg _) hz (n1_nonneg _) hu
  have h2 := mul_le_mul4 _ _ _ _ (n1_nonneg _) hz0
    (Rat.add_nonneg (n1_nonneg (hingeB U s)) (n1_nonneg (hingeA U s))) (show n1 (hingeB U s)+n1 (hingeA U s)≤M+M by grind)
  have h3 := n1_fstep_le (zS0 fc s) (zf s) (uS fc s) (hingeA U s) (hingeB U s)
  have hfin := Rat.mul_le_mul_of_nonneg_right hcap hε
  have hm : 0≤M := Rat.mul_nonneg (w_cap_in_nonneg dep s) hε
  have hbig : M≤wCap dep (sG s)*ε := by
    have z := Rat.mul_nonneg (power_nonneg 142) hm
    have b := Rat.mul_nonneg (Rat.mul_nonneg (power_nonneg 4100) (power_nonneg 800)) hε
    dsimp only [M] at hm z ⊢
    grind
  have hc : n1 (fstep (zS0 fc s) (zf s) (uS fc s) (hingeA U s) (hingeB U s))≤wCap dep (sG s)*ε := by
    dsimp only [M] at hA hB h2
    grind
  intro f k
  by_cases he : f=sG s
  · subst f
    simp only [runStep,ite_true]
    unfold newVals
    split
    · exact Rat.le_trans hA hbig
    · split
      · exact Rat.le_trans hB hbig
      · exact hc
  · simpa only [runStep,he,ite_false] using hU f k

theorem w_depth_run (fc : Nat → Tri3) (dep : Nat → Nat) (zf : Step → Point Rat) (ε : Rat)
    (hε : 0≤ε) (ss : List Step) (U : Nat → Nat → Point Rat)
    (hs : ∀ s∈ss, wBoundStep fc dep s=true ∧ n1 (zf s)≤power 4100*ε)
    (hU : ∀ f k, n1 (U f k)≤wCap dep f*ε) :
    ∀ f k, n1 (fieldRun fc zf ss U f k)≤wCap dep f*ε := by
  induction ss generalizing U with
  | nil => exact hU
  | cons s ss ih =>
    have hb := hs s (List.mem_cons_self ..)
    exact ih (runStep fc zf U s) (fun a ha => hs a (List.mem_cons_of_mem _ ha))
      (w_depth_step fc dep zf U ε s hε hb.1 hb.2 hU)

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_depth_run
