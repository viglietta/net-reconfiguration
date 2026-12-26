import Blooming.SweepIssue
import Blooming.BitMachineBoolean

namespace Bloom.Search.Binary.Turn.ReachStep
open Bridge Complexity SingleCut ConvexUnfolding SectionE.RegisteredPairMaps
open GateInit Local

def update (b : Bool) (z : Word) (s : Local.State z) :=
  Space.next (fun _ _ => b) (Masks.decode (m z)) (m z) s

theorem parsed_const (v : Bool) (xs : List Scalar) :
    Enc (fun z => update v z (Local.decode z (Local.eval xs z))) := by
  have old := parsed false xs
  unfold Next at old
  match xs with
  | p :: d :: i :: a :: b :: tail =>
    have fallback := (stack_poly false tail).stored
    have patch := Enc.done ((a.property.mask.eq b.property.mask).or (Flag.const v)) fallback
    apply Enc.congr (Enc.branch (p.property.eq (Num.fixed 0))
      (Enc.branch (d.property.eq (Num.fixed 0)) patch old) old)
    intro z
    simp only [Local.eval,List.map_cons]
    match p.val z with
    | 0 => cases d.val z <;> rfl
    | 1 => cases i.val z <;> rfl
    | 2 =>
      change nxt false z (.done (d.val z == 1), frames z (Local.eval tail z)) =
        update v z (.done (d.val z == 1), frames z (Local.eval tail z))
      cases frames z (Local.eval tail z) <;> cases (d.val z == 1) <;> rfl
    | _+3 => rfl
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] =>
    apply Enc.congr old
    intro z
    dsimp only
    rw [decode_short _ _ (by simp [Local.eval])]
    rfl

def respond (w z : Word) (v : Bool) :=
  Controller.step (m:=(parse w).1) (fun _ _ => v) z

theorem respond_time (v : Bool) :
    PolyTime (fun p => respond (firstWord p) (secondWord p) v) := by
  have core := parse_poly 10 _ (take_poly secondWord_polyTime (block_poly 10))
    (fun z ys => Controller.encode (update v z (Local.decode z ys))) (parsed_const v)
  refine polyTime_congr (fun z => ?_) (cat_poly core (drop_poly secondWord_polyTime (block_poly 10)))
  rw [block_size,respond,Controller.step,Controller.rewriteBlock_eq]
  rfl

def gate (f : Word → Bool) : EdgeTest := fun w s t => f (code w s t)

theorem change (f : Word → Bool) (w z : Word) :
    Controller.step (gate f w) z = respond w z (f (issue w z)) := by
  simp only [respond,Controller.step,Controller.rewriteBlock]
  congr 2
  unfold issue
  dsimp only
  generalize Controller.request _ _ = p
  rcases p with _|⟨s,t⟩ <;> rfl

open Driver (outer inner)
variable {L : Complexity.Language} (P : Alternatives.Routine L)

def outside (p : Word) :=
  let w := firstWord p
  let z := secondWord p
  match output w z with
  | some b => [true,b]
  | none => Driver.inner w z (P.init (issue w z))

def inside (p : Word) :=
  let pair := firstWord p
  let w := firstWord pair
  let z := secondWord pair
  let v := P.update (secondWord p)
  if v.headD false then Driver.outer w (respond w z (v[1]?.getD false))
  else Driver.inner w z v

def step (u : Word) :=
  let x := u.drop 2
  if u[1]? = some true then inside P x else outside P x

theorem outside_time : PolyTime (outside P) := by
  have beginQuery := cat_poly (const_poly [false,true])
    (pair_poly (pair_poly firstWord_polyTime secondWord_polyTime) (P.init_time.comp issue_time))
  have done := cat_poly (const_poly [true]) Driver.output_time
  refine polyTime_congr (fun p => ?_)
    (cond_poly (eq_poly Driver.output_time (const_poly [])) beginQuery done)
  simp only [outside,Function.comp_def]
  cases output (firstWord p) (secondWord p) <;> rfl

theorem inside_time : PolyTime (inside P) := by
  have w := firstWord_polyTime.comp firstWord_polyTime
  have z := secondWord_polyTime.comp firstWord_polyTime
  have v := P.step_time.comp secondWord_polyTime
  have pending := cat_poly (const_poly [false,true]) (pair_poly (pair_poly w z) v)
  have result := cond_poly (drop_poly v (const_poly [false]))
    ((respond_time true).comp firstWord_polyTime)
    ((respond_time false).comp firstWord_polyTime)
  have resumeTime := cat_poly (const_poly [false,false]) (pair_poly w result)
  refine polyTime_congr (fun p => ?_) (cond_poly v resumeTime pending)
  simp only [inside,Function.comp_def]
  cases P.update (secondWord p) with
  | nil => rfl
  | cons b bs =>
    cases b
    · rfl
    cases bs with
    | nil => rfl
    | cons u _ => cases u <;> rfl

theorem step_time : PolyTime (step P) := by
  have a := drop_poly polyTime_id (const_poly [false])
  have b := drop_poly polyTime_id (const_poly [false,false])
  refine polyTime_congr (fun w => ?_)
    (cond_poly a ((inside_time P).comp b) ((outside_time P).comp b))
  cases w with
  | nil => rfl
  | cons _ u =>
    cases u with
    | nil => rfl
    | cons b _ => cases b <;> rfl

end Bloom.Search.Binary.Turn.ReachStep
