import Bridge.EmitBirth
import Bridge.FixedPhysical

namespace Bridge.Emit.Fixed
open Complexity ConvexUnfolding
open SectionC DividedDifference ExprSafety LiteralStellarBirth
open StellarHistoryJet (Birth)
open SectionI.Reg (VExpr V3 facetSlots extR birthTemplatesR birthTemplatesR_subst)
open Calc (Num Vec num add mul div)

open HistoryPlan CyclicHistory

inductive Faces : (Input → List EFacet) → Prop where
  | nil : Faces (fun _ => [])
  | cons {f fs} : Face f → Faces fs → Faces (fun i => f i :: fs i)

namespace Faces
variable {fs gs : Input → List EFacet}

theorem fixed (xs : List EFacet) : Faces (fun _ => xs) := by
  induction xs with
  | nil => exact .nil
  | cons f _ ih => exact .cons (.fixed f) ih

theorem append (h : Faces fs) (k : Faces gs) : Faces (fun i => fs i ++ gs i) := by
  induction h with
  | nil => exact k
  | cons f _ ih => exact .cons f ih

theorem pre (h : Faces fs) (n : Nat) : Faces (fun i => (fs i).take n) := by
  induction h generalizing n with
  | nil => simp only [List.take_nil]; exact .nil
  | cons f _ ih =>
    cases n with
    | zero => exact .nil
    | succ n => exact .cons f (ih n)

theorem post (h : Faces fs) (n : Nat) : Faces (fun i => (fs i).drop n) := by
  induction h generalizing n with
  | nil => simp only [List.drop_nil]; exact .nil
  | cons f tail ih =>
    cases n with
    | zero => exact .cons f tail
    | succ n => exact ih n

theorem lookup (h : Faces fs) (n : Nat) :
    (∀ i, (fs i)[n]? = none) ∨ ∃ f, Face f ∧ ∀ i, (fs i)[n]? = some (f i) := by
  induction h generalizing n with
  | nil => left; simp
  | @cons f fs hf _ ih =>
    cases n with
    | zero => exact .inr ⟨f,hf,fun _ => rfl⟩
    | succ n => simpa only [List.getElem?_cons_succ] using ih n

theorem children {f : Input → EFacet} (hf : Face f)
    (c : Coefficients) {r : Input → Rat} (hr : Num word r) :
    Faces (fun i => LiteralStellarHistory.split (f i) (c.birth (r i))) := by
  obtain ⟨v,l,m,n⟩ := hf.children c hr
  exact .cons ⟨hf.b,hf.c,v,l⟩ (.cons ⟨hf.c,hf.a,v,m⟩ (.cons ⟨hf.a,hf.b,v,n⟩ .nil))

theorem run {H : Word → Word} (hp : PolyTime H) (h : Faces fs) (rs : List Recipe) (k : Nat) :
    Faces (fun i => (history (fs i) (actions FixedGuardData.coefficients (births i H) k rs)).getD []) := by
  induction rs generalizing fs k with
  | nil => exact h
  | cons r rs ih =>
    rcases h.lookup r.address.facetIndex with none|⟨f,hf,hit⟩
    · simp only [actions,history,CyclicHistory.step,none,Option.bind_eq_bind,Option.bind_none,Option.getD_none]
      exact .nil
    · let c := coefficientAt FixedGuardData.coefficients r.coefficient r.swap
      have mid := children (hf.turn r.address.turn) c (relief H hp k)
      have next := ((h.pre r.address.facetIndex).append mid).append (h.post (r.address.facetIndex+1))
      simp only [actions,history,CyclicHistory.step,hit,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
      exact ih next (k+1)

end Faces

theorem fixedFaces {H : Word → Word} (hp : PolyTime H) :
    Faces (fun i => FixedPhysical.facets (N i) (J i) (T i) (lengthOf H i)) :=
  Faces.run hp (.fixed (MacroCircuitLift.facets FixedPhysical.env)) FixedGuardData.plan 0

end Bridge.Emit.Fixed
