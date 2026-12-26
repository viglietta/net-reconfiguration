import Bridge.GateAdvance
import Bridge.PassSearch

namespace Bridge.FilterSearch
open SingleCut Complexity ConvexUnfolding SectionE.RegisteredPairMaps
open GateInit GateAdvance Wire TotalSpace PassSearch

abbrev Gate := ∀ bits : Word, Masks.Mask (Width bits) → Masks.Mask (Width bits) → Bool
def Fast (g : Gate) : Prop :=
  ∀ {a b : ∀ z, Masks.Mask (m z)}, Mask a → Mask b →
    Flag (fun z => g (mesh z) (a z) (b z))

variable (g : Gate)

def update (z : Word) (s : State z) :=
  Space.next (g (mesh z)) (Masks.decode (m z)) (m z) s

private theorem parsed_gate (fast : Fast g) (xs : List Scalar) :
    Enc (fun z => update g z (decode z (eval xs z))) := by
  have old := parsed .weak xs
  unfold Next at old
  match xs with
  | p :: d :: i :: a :: b :: tail =>
    have fallback := (stack_poly .weak tail).stored
    have patch := Enc.done ((a.property.mask.eq b.property.mask).or
      (fast a.property.mask b.property.mask)) fallback
    apply Enc.congr (Enc.branch (p.property.eq (Num.fixed 0))
      (Enc.branch (d.property.eq (Num.fixed 0)) patch old) old)
    intro z
    simp only [eval,List.map_cons]
    match p.val z with
    | 0 => cases d.val z <;> rfl
    | 1 => cases i.val z <;> rfl
    | 2 =>
      change nxt .weak z (.done (d.val z == 1), frames z (eval tail z)) =
        update g z (.done (d.val z == 1), frames z (eval tail z))
      cases frames z (eval tail z) <;> cases (d.val z == 1) <;> rfl
    | _+3 => rfl
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] =>
    apply Enc.congr old
    intro z
    dsimp only
    rw [decode_short _ _ (by simp [eval])]
    rfl

def advance (w : Word) := Controller.step (g (base w))
def go (z : Word) := advance g (firstWord z) (secondWord z)

theorem go_poly (fast : Fast g) : PolyTime (go g) := by
  have core := parse_poly 10 _ (take_poly secondWord_polyTime (block_poly 10))
    (fun z ys => Controller.encode (update g z (decode z ys))) (parsed_gate g fast)
  refine polyTime_congr (fun z => ?_) (cat_poly core (drop_poly secondWord_polyTime (block_poly 10)))
  rw [block_size,go,advance,Controller.step,Controller.rewriteBlock_eq]
  rfl

def answer (r : Rule) (w : Word) : Bool :=
  if Framed w then
    let x := Binary.cuts (Width (base w)) (fields w).2.1
    let y := Binary.cuts (Width (base w)) (fields w).2.2
    if test r (base w) x && test r (base w) y then
      Space.path (g (base w)) (Masks.decode _) (Width (base w)) x y
    else false
  else false

variable (r : Rule)
def Path (w : Word) := Reach (Controller.Step (g (base w))) (Execution.initialCode r w)

theorem finish_code (w : Word) :
    Path g r w (Controller.encode (m := Width (base w)) (.done (answer g r w),[])) := by
  apply Controller.forward (start_good r w)
  unfold start answer
  split
  · unfold Decision.start
    dsimp only
    split
    · exact Space.runs ..
    · exact .refl _
  · exact .refl _

def limit (n : Nat) := 2*n+2+5*(3*n+1)*(3*n+2)
theorem limit_poly : PolynomialBound limit := by
  have a := (PolynomialBound.constant 3).mul PolynomialBound.identity
  exact (((PolynomialBound.constant 2).mul PolynomialBound.identity).add
    (PolynomialBound.constant 2)).add (((PolynomialBound.constant 5).mul
      (a.add (PolynomialBound.constant 1))).mul (a.add (PolynomialBound.constant 2)))

theorem room {w z : Word} (h : Path g r w z) :
    (packet w z).length ≤ limit w.length := by
  have h1 := Controller.workspace (e:=g (base w)) (start_good r w) h
  have h2 : Width (base w) ≤ 3*w.length := Nat.mul_le_mul_left 3 (base_length w)
  have h3 := Nat.le_trans h1 (Nat.mul_le_mul
    (Nat.mul_le_mul_left 5 (Nat.add_le_add_right h2 1)) (Nat.add_le_add_right h2 2))
  rw [packet,List.length_cons,pairWords_length,limit]
  omega

theorem trace (w : Word) :
    Cycle.Trace (pass (go g)) (limit w.length) (packet w (Execution.initialCode r w))
      (answer g r w) := by
  have p := finish_code g r w
  suffices ∀ x y, Reach (Controller.Step (g (base w))) x y →
      Path g r w x → Execution.readAnswer w y = some (answer g r w) →
      Cycle.Trace (pass (go g)) (limit w.length) (packet w x) (answer g r w) from
    this _ _ p (.refl _) (Controller.halt_iff.mpr rfl)
  intro x y q
  induction q with
  | refl x => exact fun path stop => .finish (room g r path) (finish stop)
  | @step x y z edge _ ih =>
    intro path stop
    cases h : Execution.readAnswer w x with
    | some b =>
      have same := Controller.unique (e:=g (base w)) path p h (Controller.halt_iff.mpr rfl)
      subst b
      exact .finish (room g r path) (finish h)
    | none =>
      refine .next (room g r path) ?_ (ih (Reach.trans path (.single edge)) stop)
      change pass (go g) (packet w x) = packet w y
      have eq : advance g w x = y := edge
      simp [pass,packet,(read_pending w x).mpr h,firstWord_pair,go,secondWord_pair,eq]

theorem membership (fast : Fast g) : TapeSpace.InPSPACE (fun w => answer g r w = true) :=
  Cycle.space (L := answer g r) (boot r) (pass_poly (go_poly g fast)) limit_poly (trace g r)

end Bridge.FilterSearch
