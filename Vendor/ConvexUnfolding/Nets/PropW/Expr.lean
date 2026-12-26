module

public import ConvexUnfolding.Nets.Registered.ExprEval
public import ConvexUnfolding.Nets.Exterior.ExtAcceptance

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered evaluation of rational expressions over an input environment

* `Ex`: rational expressions over environment variables (`var i`), with `+ - * /` (total
  division, `q/0 = 0`, as Lean's `Rat`), negation, `min`, `max`.
  `BEx`: Boolean expressions (`<`, `≤`, `=` of `Ex`, connectives, `ite`).
* `ev env`, `bev env`: their values on `env : List Rat` (`var i` reads `env.getD i 0`).
* `exW e`, `bexW p`: registered programs. **Proved:** `exW_polyTime e`, `bexW_polyTime p` for
  every expression (structural induction, all input words), and `exW_rep`/`bexW_eval`: on an
  input `encodeList ws` with `EnvRep ws env` the output represents `ev env e`, resp. equals
  `[bev env p]`. No size hypothesis is needed: the expression is fixed.
* `Br`: finite decision trees whose tests are `BEx` (a free monad); `evalBr env` follows the
  branch selected by the tests, `flat : Br BEx → BEx` turns a tree into one `ite` expression,
  `bev_flat` proves it is evaluated as the tree.
* `dtreeF k G`: a registered program that applies `G u` (for the first `k` bits `u` of the first
  component) to the second component; `dtreeF_spec`, and `dtreeF_polyTime` when every `G u` is
  `PolyTime`. This generalises EXT's `dtree`.

Cost note (stated, not hidden): the programs follow the expression trees without sharing, so
for a large fixed expression the polynomial bound has astronomically large constants (and
degree). This is a statement about the registered `PolyTime` definition, not about practical
running time.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.X1W

open Complexity
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredWordViews
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_spec combine_polyTime)
open ConvexUnfolding.SectionE.SignedRationalNormalization (encode)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList nthWord nthWord_spec nthWord_polyTime
  pairWords_ne_nil)
open ConvexUnfolding.SectionF.SignedRationalField
open ConvexUnfolding.SectionF.SupportingPlaneProgram
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionI.Reg (ratWord ratWord_represents ratInvTotalW ratInvTotalW_polyTime
  represents_invTotal represents_neg)
open ConvexUnfolding.SectionI.Ext (nonemptyW nonemptyW_spec nonemptyW_polyTime)

/-! ### Syntax and values -/

inductive Ex where
  | var (i : Nat)
  | const (q : Rat)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  | div (a b : Ex)
  | neg (a : Ex)
  | min (a b : Ex)
  | max (a b : Ex)

inductive BEx where
  | lit (b : Bool)
  | lt (a b : Ex)
  | le (a b : Ex)
  | eq (a b : Ex)
  | and (p q : BEx)
  | or (p q : BEx)
  | not (p : BEx)
  | ite (c p q : BEx)

def ev (env : List Rat) : Ex → Rat
  | .var i => env.getD i 0
  | .const q => q
  | .add a b => ev env a+ev env b
  | .sub a b => ev env a-ev env b
  | .mul a b => ev env a*ev env b
  | .div a b => ev env a/ev env b
  | .neg a => -ev env a
  | .min a b => Min.min (ev env a) (ev env b)
  | .max a b => Max.max (ev env a) (ev env b)

def bev (env : List Rat) : BEx → Bool
  | .lit b => b
  | .lt a b => decide (ev env a<ev env b)
  | .le a b => decide (ev env a≤ev env b)
  | .eq a b => decide (ev env a=ev env b)
  | .and p q => bev env p && bev env q
  | .or p q => bev env p || bev env q
  | .not p => !bev env p
  | .ite c p q => if bev env c then bev env p else bev env q

/-! ### Registered comparisons -/

def ltW (f g : W → W) (w : W) : W := ConvexUnfolding.SectionE.SignedRationalComparison.comparisonWord (pairWith f g w)
def leW (f g : W → W) : W → W := combine (fun a _ => !a) (ltW g f) (ltW g f)
def eqW (f g : W → W) : W → W := combine (fun a b => !a && !b) (ltW f g) (ltW g f)

theorem ltW_polyTime (f g : W → W) (hf : PolyTime f) (hg : PolyTime g) : PolyTime (ltW f g) :=
  polyTime_comp (g:=ConvexUnfolding.SectionE.SignedRationalComparison.comparisonWord)
    ConvexUnfolding.SectionE.SignedRationalComparison.comparisonWord_polyTime (pairWith_polyTime f g hf hg)
theorem leW_polyTime (f g : W → W) (hf : PolyTime f) (hg : PolyTime g) : PolyTime (leW f g) :=
  combine_polyTime _ _ _ (ltW_polyTime g f hg hf) (ltW_polyTime g f hg hf)
theorem eqW_polyTime (f g : W → W) (hf : PolyTime f) (hg : PolyTime g) : PolyTime (eqW f g) :=
  combine_polyTime _ _ _ (ltW_polyTime f g hf hg) (ltW_polyTime g f hg hf)

theorem ltW_spec {f g : W → W} {w : W} {p q : Rat} (hf : Represents (f w) p) (hg : Represents (g w) q) :
    ltW f g w=[decide (p<q)] := Represents.less hf hg

theorem leW_spec {f g : W → W} {w : W} {p q : Rat} (hf : Represents (f w) p) (hg : Represents (g w) q) :
    leW f g w=[decide (p≤q)] := by
  rw [leW,combine_spec,ltW_spec hg hf]
  exact congrArg (fun b => [b]) (not_lt_bit q p)

theorem rat_eq_bit (p q : Rat) : (!decide (p<q) && !decide (q<p))=decide (p=q) := by
  by_cases h : p=q
  · subst h; simp [Rat.lt_irrefl]
  · rcases Rat.le_total (a:=p) (b:=q) with h1 | h1
    · have hl : p<q := Rat.lt_of_le_of_ne h1 h
      simp [hl,h]
    · have hl : q<p := Rat.lt_of_le_of_ne h1 (Ne.symm h)
      simp [hl,h]

theorem eqW_spec {f g : W → W} {w : W} {p q : Rat} (hf : Represents (f w) p) (hg : Represents (g w) q) :
    eqW f g w=[decide (p=q)] := by
  rw [eqW,combine_spec,ltW_spec hf hg,ltW_spec hg hf]
  exact congrArg (fun b => [b]) (rat_eq_bit p q)

/-! ### Environment variables -/

/-- The word of the rational `0`. -/
def zw : W := encode false [] [true]

theorem zw_rep : Represents zw 0 := represents_zero

theorem not_represents_nil (q : Rat) : ¬Represents [] q := by
  rintro ⟨s,n,d,h,_,_⟩
  exact pairWords_ne_nil _ _ h.symm

/-- `ws` represents `env` position by position (out of range: the zero word and `0`). -/
def EnvRep (ws : List W) (env : List Rat) : Prop := ∀ i, Represents (ws.getD i zw) (env.getD i 0)

def nthW (i : Nat) (w : W) : W := nthWord (pairWith (fun w => w) (constWord (List.replicate i true)) w)

theorem nthW_polyTime (i : Nat) : PolyTime (nthW i) :=
  polyTime_comp (g:=nthWord) nthWord_polyTime (pairWith_polyTime _ _ polyTime_id (constWord_polyTime _))

theorem nthW_spec (i : Nat) (ws : List W) : nthW i (encodeList ws)=ws.getD i [] := by
  simp [nthW,pairWith,constWord,nthWord_spec]

def varW (i : Nat) : W → W := condWord (fun w => nonemptyW (nthW i w)) (nthW i) (constWord zw)

theorem varW_polyTime (i : Nat) : PolyTime (varW i) :=
  condWord_polyTime _ _ _ (polyTime_comp (g:=nonemptyW) nonemptyW_polyTime (nthW_polyTime i))
    (nthW_polyTime i) (constWord_polyTime _)

theorem varW_rep {ws : List W} {env : List Rat} (h : EnvRep ws env) (i : Nat) :
    Represents (varW i (encodeList ws)) (env.getD i 0) := by
  have hi := h i
  rw [varW,condWord_spec,nonemptyW_spec,nthW_spec]
  by_cases hl : i<ws.length
  · have e1 : ws.getD i []=ws[i] := by simp [List.getD_eq_getElem?_getD,hl]
    have e2 : ws.getD i zw=ws[i] := by simp [List.getD_eq_getElem?_getD,hl]
    rw [e2] at hi
    rw [e1]
    cases hw : ws[i] with
    | nil => rw [hw] at hi; exact absurd hi (not_represents_nil _)
    | cons b u => rw [hw] at hi; simpa using hi
  · have e1 : ws.getD i []=[] := by simp [List.getD_eq_getElem?_getD,hl]
    have e2 : ws.getD i zw=zw := by simp [List.getD_eq_getElem?_getD,hl]
    rw [e2] at hi
    rw [e1]
    simpa [constWord] using hi

/-! ### Registered expression evaluation -/

def exW : Ex → W → W
  | .var i => varW i
  | .const q => constWord (ratWord q)
  | .add a b => qadd (exW a) (exW b)
  | .sub a b => qsub (exW a) (exW b)
  | .mul a b => qmul (exW a) (exW b)
  | .div a b => qmul (exW a) (fun w => ratInvTotalW (exW b w))
  | .neg a => fun w => ratNeg (exW a w)
  | .min a b => condWord (leW (exW a) (exW b)) (exW a) (exW b)
  | .max a b => condWord (leW (exW a) (exW b)) (exW b) (exW a)

theorem exW_polyTime : ∀ e : Ex, PolyTime (exW e)
  | .var i => varW_polyTime i
  | .const _ => constWord_polyTime _
  | .add a b => qadd_polyTime _ _ (exW_polyTime a) (exW_polyTime b)
  | .sub a b => qsub_polyTime _ _ (exW_polyTime a) (exW_polyTime b)
  | .mul a b => qmul_polyTime _ _ (exW_polyTime a) (exW_polyTime b)
  | .div a b => qmul_polyTime _ _ (exW_polyTime a)
      (polyTime_comp (g:=ratInvTotalW) ratInvTotalW_polyTime (exW_polyTime b))
  | .neg a => polyTime_comp (g:=ratNeg) ratNeg_polyTime (exW_polyTime a)
  | .min a b => condWord_polyTime _ _ _ (leW_polyTime _ _ (exW_polyTime a) (exW_polyTime b))
      (exW_polyTime a) (exW_polyTime b)
  | .max a b => condWord_polyTime _ _ _ (leW_polyTime _ _ (exW_polyTime a) (exW_polyTime b))
      (exW_polyTime b) (exW_polyTime a)

theorem rat_div_eq (p q : Rat) : p*(1/q)=p/q := by
  rw [Rat.div_def p q,Rat.div_def 1 q,Rat.one_mul]

theorem rat_min_eq (p q : Rat) : Min.min p q=(if p≤q then p else q) := rfl
theorem rat_max_eq (p q : Rat) : Max.max p q=(if p≤q then q else p) := rfl

theorem exW_rep {ws : List W} {env : List Rat} (h : EnvRep ws env) :
    ∀ e : Ex, Represents (exW e (encodeList ws)) (ev env e)
  | .var i => varW_rep h i
  | .const q => ratWord_represents q
  | .add a b => qadd_represents (exW_rep h a) (exW_rep h b)
  | .sub a b => qsub_represents (exW_rep h a) (exW_rep h b)
  | .mul a b => qmul_represents (exW_rep h a) (exW_rep h b)
  | .div a b => by
      have := qmul_represents (f:=exW a) (g:=fun w => ratInvTotalW (exW b w)) (exW_rep h a)
        (represents_invTotal (exW_rep h b))
      rw [rat_div_eq] at this
      exact this
  | .neg a => represents_neg (exW_rep h a)
  | .min a b => by
      show Represents (condWord _ _ _ _) (Min.min (ev env a) (ev env b))
      rw [condWord_spec,leW_spec (exW_rep h a) (exW_rep h b),rat_min_eq]
      by_cases hc : ev env a≤ev env b
      · simp only [hc,decide_true,List.headD_cons,ite_true]; exact exW_rep h a
      · simp only [hc,decide_false,List.headD_cons,ite_false]
        exact exW_rep h b
  | .max a b => by
      show Represents (condWord _ _ _ _) (Max.max (ev env a) (ev env b))
      rw [condWord_spec,leW_spec (exW_rep h a) (exW_rep h b),rat_max_eq]
      by_cases hc : ev env a≤ev env b
      · simp only [hc,decide_true,List.headD_cons,ite_true]; exact exW_rep h b
      · simp only [hc,decide_false,List.headD_cons,ite_false]
        exact exW_rep h a

/-! ### Registered Boolean expressions -/

def bexW : BEx → W → W
  | .lit b => bitWord b
  | .lt a b => ltW (exW a) (exW b)
  | .le a b => leW (exW a) (exW b)
  | .eq a b => eqW (exW a) (exW b)
  | .and p q => combine (· && ·) (bexW p) (bexW q)
  | .or p q => combine (· || ·) (bexW p) (bexW q)
  | .not p => combine (fun a _ => !a) (bexW p) (bexW p)
  | .ite c p q => condWord (bexW c) (bexW p) (bexW q)

theorem bexW_polyTime : ∀ p : BEx, PolyTime (bexW p)
  | .lit b => bitWord_polyTime b
  | .lt a b => ltW_polyTime _ _ (exW_polyTime a) (exW_polyTime b)
  | .le a b => leW_polyTime _ _ (exW_polyTime a) (exW_polyTime b)
  | .eq a b => eqW_polyTime _ _ (exW_polyTime a) (exW_polyTime b)
  | .and p q => combine_polyTime _ _ _ (bexW_polyTime p) (bexW_polyTime q)
  | .or p q => combine_polyTime _ _ _ (bexW_polyTime p) (bexW_polyTime q)
  | .not p => combine_polyTime _ _ _ (bexW_polyTime p) (bexW_polyTime p)
  | .ite c p q => condWord_polyTime _ _ _ (bexW_polyTime c) (bexW_polyTime p) (bexW_polyTime q)

theorem bexW_eval {ws : List W} {env : List Rat} (h : EnvRep ws env) :
    ∀ p : BEx, bexW p (encodeList ws)=[bev env p]
  | .lit b => bitWord_spec b _
  | .lt a b => ltW_spec (exW_rep h a) (exW_rep h b)
  | .le a b => leW_spec (exW_rep h a) (exW_rep h b)
  | .eq a b => eqW_spec (exW_rep h a) (exW_rep h b)
  | .and p q => by rw [bexW,combine_spec,bexW_eval h p,bexW_eval h q]; rfl
  | .or p q => by rw [bexW,combine_spec,bexW_eval h p,bexW_eval h q]; rfl
  | .not p => by rw [bexW,combine_spec,bexW_eval h p]; rfl
  | .ite c p q => by
      rw [bexW,condWord_spec,bexW_eval h c,bexW_eval h p,bexW_eval h q]
      show _=[if bev env c then bev env p else bev env q]
      cases bev env c <;> rfl

/-! ### Decision trees with `BEx` tests -/

inductive Br (α : Type) where
  | ret (a : α)
  | test (c : BEx) (t f : Br α)

def Br.bind {α β : Type} : Br α → (α → Br β) → Br β
  | .ret a, k => k a
  | .test c t f, k => .test c (t.bind k) (f.bind k)

instance : Monad Br where
  pure := .ret
  bind := Br.bind

def evalBr {α : Type} (env : List Rat) : Br α → α
  | .ret a => a
  | .test c t f => if bev env c then evalBr env t else evalBr env f

theorem evalBr_pure {α : Type} (env : List Rat) (a : α) : evalBr env (pure a : Br α)=a := rfl

theorem evalBr_bind {α β : Type} (env : List Rat) (k : α → Br β) :
    ∀ t : Br α, evalBr env (t >>= k)=evalBr env (k (evalBr env t))
  | .ret _ => rfl
  | .test c t f => by
      show (if bev env c then evalBr env (t >>= k) else evalBr env (f >>= k))=_
      rw [evalBr_bind env k t,evalBr_bind env k f]
      show _=evalBr env (k (if bev env c then evalBr env t else evalBr env f))
      cases bev env c <;> rfl

/-- A test as a tree: `true` iff the test holds. -/
def cmp (c : BEx) : Br Bool := .test c (.ret true) (.ret false)

theorem evalBr_cmp (env : List Rat) (c : BEx) : evalBr env (cmp c)=bev env c := by
  show (if bev env c then true else false)=_
  cases bev env c <;> rfl

/-- A tree of Boolean expressions as one expression. -/
def flat : Br BEx → BEx
  | .ret p => p
  | .test c t f => .ite c (flat t) (flat f)

theorem bev_flat (env : List Rat) : ∀ t : Br BEx, bev env (flat t)=bev env (evalBr env t)
  | .ret _ => rfl
  | .test c t f => by
      show (if bev env c then bev env (flat t) else bev env (flat f))=
        bev env (if bev env c then evalBr env t else evalBr env f)
      rw [bev_flat env t,bev_flat env f]
      cases bev env c <;> rfl

/-! ### Functions of a bounded prefix, with a per-prefix registered program -/

def dropHeadW : W → W := pairWith (fun w => tailWord (firstWord w)) secondWord
def headBitW (w : W) : W := headWord (firstWord w)
def nonemptyFirstW (w : W) : W := nonemptyW (firstWord w)

theorem dropHeadW_polyTime : PolyTime dropHeadW :=
  pairWith_polyTime _ _ (polyTime_comp (g:=tailWord) tailWord_polyTime firstWord_polyTime)
    secondWord_polyTime

/-- On `pairWords e r`: `G u r` with `u` the first `k` bits of `e`. -/
def dtreeF : Nat → (List Bool → W → W) → W → W
  | 0, G => fun w => G [] (secondWord w)
  | k+1, G => condWord nonemptyFirstW
      (condWord headBitW (fun w => dtreeF k (fun u => G (true::u)) (dropHeadW w))
        (fun w => dtreeF k (fun u => G (false::u)) (dropHeadW w)))
      (fun w => G [] (secondWord w))

theorem dtreeF_spec : ∀ (k : Nat) (G : List Bool → W → W) (e r : W),
    dtreeF k G (pairWords e r)=G (e.take k) r
  | 0, G, e, r => by simp [dtreeF]
  | k+1, G, e, r => by
    simp only [dtreeF,condWord_spec,nonemptyFirstW,headBitW,nonemptyW_spec,headWord_spec,
      firstWord_pair,secondWord_pair]
    cases e with
    | nil => simp
    | cons b u =>
      have hd : dropHeadW (pairWords (b::u) r)=pairWords u r := by
        simp [dropHeadW,pairWith,tailWord]
      cases b <;> simp [hd,dtreeF_spec k]

theorem dtreeF_polyTime : ∀ (k : Nat) (G : List Bool → W → W), (∀ u, PolyTime (G u)) →
    PolyTime (dtreeF k G)
  | 0, G, hG => polyTime_comp (g:=G []) (hG []) secondWord_polyTime
  | k+1, G, hG => condWord_polyTime _ _ _
      (polyTime_comp (g:=nonemptyW) nonemptyW_polyTime firstWord_polyTime)
      (condWord_polyTime _ _ _ (polyTime_comp (g:=headWord) headWord_polyTime firstWord_polyTime)
        (polyTime_comp (g:=dtreeF k (fun u => G (true::u)))
          (dtreeF_polyTime k _ (fun _ => hG _)) dropHeadW_polyTime)
        (polyTime_comp (g:=dtreeF k (fun u => G (false::u)))
          (dtreeF_polyTime k _ (fun _ => hG _)) dropHeadW_polyTime))
      (polyTime_comp (g:=G []) (hG []) secondWord_polyTime)

end ConvexUnfolding.SectionI.X1W
