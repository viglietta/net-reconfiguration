import ReachTick

namespace Bloom.Search.Binary.Turn.ReachStep
open Bridge Complexity SingleCut ConvexUnfolding SectionE.RegisteredPairMaps
open GateInit Local
variable {L : Complexity.Language} (P : Alternatives.Routine L)

def cap (l : Nat) := 3 + 2 * Driver.base l + powerBound P.c P.k (5*l+2)

theorem cap_poly : PolynomialBound (cap P) := by
  have start := ((PolynomialBound.constant 2).mul PolynomialBound.identity).add
    (PolynomialBound.constant 1)
  have s : PolynomialBound Driver.base := start.add
    (((PolynomialBound.constant 5).mul (PolynomialBound.identity.add
      (PolynomialBound.constant 1))).mul (PolynomialBound.identity.add (PolynomialBound.constant 2)))
  have limit := ((PolynomialBound.constant 5).mul PolynomialBound.identity).add
    (PolynomialBound.constant 2)
  exact ((PolynomialBound.constant 3).add ((PolynomialBound.constant 2).mul s)).add
    ((PolynomialBound.power P.c P.k).comp limit)

variable {w z : Word} {b : Bool}
def room (w z : Word) := z.length ≤ 5*(w.length+1)*(w.length+2)

theorem start_bound (h : room w z) : (Driver.outer w z).length ≤ cap P w.length := by
  unfold room at h
  simp only [Driver.outer,List.length_cons,pairWords_length,cap,Driver.base]
  omega

theorem service_bound (h : room w z) (x : Word)
    (hx : x.length ≤ powerBound P.c P.k (issue w z).length) :
    (Driver.inner w z x).length ≤ cap P w.length := by
  have a := Nat.le_trans hx (powerBound_mono P.c P.k (Turn.size w z))
  unfold room at h
  simp only [Driver.inner,List.length_cons,pairWords_length,cap,Driver.base]
  omega

theorem service (h : room w z) {x : Word} {v : Bool}
    (jobRun : Cycle.Trace P.update (powerBound P.c P.k (issue w z).length) x v)
    (rest : Cycle.Trace (step P) (cap P w.length) (Driver.outer w (respond w z v)) b) :
    Cycle.Trace (step P) (cap P w.length) (Driver.inner w z x) b := by
  induction jobRun with
  | finish small out =>
    refine .next (service_bound P h _ small) ?_ rest
    simp [step,inside,Driver.outer,firstWord_pair,secondWord_pair,out]
  | next small out _ ih =>
    refine .next (service_bound P h _ small) ?_ (ih rest)
    simp [step,inside,Driver.inner,firstWord_pair,secondWord_pair,out]

variable {n : Nat}
def beginCode (s t : Masks.Mask n) := Controller.encode (m:=n) (.run n s t,[])

def verdict (w : Word) (s t : Masks.Mask n) :=
  Space.path (fun a b => P.answer (code w a b)) (Masks.decode n) n s t

theorem trace (w : Word) (s t : Masks.Mask n) (eq : (parse w).1 = n) :
    Cycle.Trace (step P) (cap P w.length) (Driver.outer w (beginCode s t)) (verdict P w s t) := by
  subst n
  let k := (parse w).1
  have complete :
      Reach (Controller.Step (gate P.answer w)) (beginCode s t)
        (Controller.encode (m:=k) (.done (verdict P w s t),[])) :=
    Controller.forward Space.Fits.empty (Space.runs (gate P.answer w) (Masks.decode k) k k s t [])
  suffices ∀ x y, Reach (Controller.Step (gate P.answer w)) x y →
      Reach (Controller.Step (gate P.answer w)) (beginCode s t) x →
      output w y = some (verdict P w s t) →
      Cycle.Trace (step P) (cap P w.length) (Driver.outer w x) (verdict P w s t) from
    this _ _ complete (.refl _) (Controller.halt_iff.mpr rfl)
  intro x y path
  have work : ∀ u, Reach (Controller.Step (gate P.answer w)) (beginCode s t) u → room w u := by
    intro u reached
    have small : k ≤ w.length := Nat.min_le_right _ _
    apply Nat.le_trans (Controller.workspace (m:=k) (s := (.run k s t, []))
      (e:=gate P.answer w) Space.Fits.empty reached)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.add_le_add_right small 1))
      (Nat.add_le_add_right small 2)
  induction path with
  | refl x =>
    intro reached done
    refine .finish (start_bound P (work _ reached)) ?_
    simp [step,outside,firstWord_pair,secondWord_pair,done]
  | @step x y a e _ ih =>
    intro reached done
    cases q : output w x with
    | some ans =>
      have same := Controller.unique (e:=gate P.answer w) reached complete q
        (Controller.halt_iff.mpr rfl)
      subst ans
      refine .finish (start_bound P (work _ reached)) ?_
      simp [step,outside,firstWord_pair,secondWord_pair,q]
    | none =>
      have follow := ih (reached.trans (.single e)) done
      have edge : respond w x (P.answer (issue w x)) = y := (change P.answer w x).symm.trans e
      rw [←edge] at follow
      refine .next (start_bound P (work _ reached)) ?_
        (service P (work _ reached) (P.trace _) follow)
      simp [step,outside,Driver.inner,firstWord_pair,secondWord_pair,q]

end Bloom.Search.Binary.Turn.ReachStep
