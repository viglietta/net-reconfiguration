import Bridge.EmitTrace

namespace Bridge.Emit.Fixed
open Complexity ConvexUnfolding
open SectionC DividedDifference ExprSafety LiteralStellarBirth
open StellarHistoryJet (Birth)
open SectionI.Reg (VExpr V3 facetSlots extR birthTemplatesR birthTemplatesR_subst)
open Calc (Num Vec num add mul div)

open SectionI RationalArea
open SectionI.Reg (ratWord)
open HistoryPlan
noncomputable section
variable {H K : Word → Word}

private theorem corner {f : Input → EFacet} (hf : Face f) (v : Nat) (q : Labels) :
    Triple (fun i => (Con.cornerOf v q (f i)).getD ⟨0,0,0⟩) := by
  unfold Con.cornerOf
  by_cases a : q.1 = v
  · simp only [a,ite_true,Option.getD_some]; exact hf.a
  by_cases b : q.2.1 = v
  · simp only [a,b,ite_false,ite_true,Option.getD_some]; exact hf.b
  by_cases c : q.2.2 = v
  · simp only [a,b,c,ite_false,ite_true,Option.getD_some]; exact hf.c
  simp only [a,b,c,ite_false,Option.getD_none]
  exact .fixed _

private theorem select {fs : Input → List EFacet} (h : Faces fs)
    (v k : Nat) (labels : Option Labels) :
    Triple (fun i => (do
      let q ← labels
      let f ← (fs i)[k]?
      Con.cornerOf v q f).getD ⟨0,0,0⟩) := by
  cases labels with
  | none => exact .fixed _
  | some q =>
    rcases h.lookup k with e|⟨f,hf,e⟩
    · simp only [e,Option.bind_eq_bind,Option.bind_some,Option.bind_none,Option.getD_none]
      exact .fixed _
    · simp only [e,Option.bind_eq_bind,Option.bind_some]
      exact corner hf v q

theorem vertex (hp : PolyTime H) (v : Nat) :
    Triple (fun i => FixedPhysical.vertex (N i) (J i) (T i) (lengthOf H i) v) :=
  select (fixedFaces hp) v (FixedReference.pick v) (FixedGuardData.labels14[FixedReference.pick v]?)

def squeeze (hk : PolyTime K) : Num word (fun i => Con.squeezeOf (lengthOf K i)) where
  run w := Q.dyadic (K w)
  poly := polyTime_comp (g:=Q.dyadic) Q.dyadic_poly hk
  spec _ := Q.dyadic_spec _

def exterior (H K : Word → Word) (i : Input) (v : Nat) :=
  FixedPhysical.point (N i) (J i) (T i) (lengthOf H i) (lengthOf K i) v

theorem exterior_registered (hp : PolyTime H) (hk : PolyTime K) (v : Nat) :
    Nonempty (Vec word (fun i => exterior H K i v)) :=
  (vertex hp v).value (mul (squeeze hk) (squeeze hk))

def compressed (H K : Word → Word) (i : Input) (v : Nat) :=
  Val.scaleZ (Con.squeezeOf (lengthOf K i)) (exterior H K i v)

def physicalPoint (hp : PolyTime H) (hk : PolyTime K) (v : Nat) :
    Vec word (fun i => compressed H K i v) :=
  Calc.squeeze (squeeze hk) (Classical.choice (exterior_registered hp hk v))

def physicalTail (hp : PolyTime H) (hk : PolyTime K) :
    Calc word (fun i => points (externalTail (compressed H K i))) :=
  fixedList (List.range 898) _ (fun j => physicalPoint hp hk (3+j))

end
end Bridge.Emit.Fixed
