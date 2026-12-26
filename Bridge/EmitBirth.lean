import Bridge.EmitForm

namespace Bridge.Emit.Fixed
open Complexity ConvexUnfolding
open SectionC DividedDifference ExprSafety LiteralStellarBirth
open StellarHistoryJet (Birth)
open SectionI.Reg (VExpr V3 facetSlots extR birthTemplatesR birthTemplatesR_subst)
open Calc (Num Vec num add mul div)

open SectionI.Reg (birthTemplates_subst)
open HistoryPlan CyclicHistory

theorem Face.turn {f : Input → EFacet} (hf : Face f) (r : Turn) :
    Face (fun i => rotate r (f i)) := by
  cases r with
  | stay => exact hf
  | once => exact ⟨hf.b,hf.c,hf.a,hf.normal⟩
  | twice => exact ⟨hf.c,hf.a,hf.b,hf.normal⟩

private def block (f : EFacet) (b : Birth) : List Expr :=
  [(birthPoint f b).x,(birthPoint f b).y,(birthPoint f b).z,
   (side0 f b).normal.x,(side0 f b).normal.y,(side0 f b).normal.z,
   (side1 f b).normal.x,(side1 f b).normal.y,(side1 f b).normal.z,
   (side2 f b).normal.x,(side2 f b).normal.y,(side2 f b).normal.z]

private theorem substituted (f : EFacet) (b : Birth) :
    (birthTemplatesR b.b0 b.b1 b.b2).map
      (fun e => e.subst (extR (facetSlots f) b.relief)) = block f b :=
  (birthTemplatesR_subst (facetSlots f) b).trans (birthTemplates_subst f b)

private theorem coordinates {f : Input → EFacet} (hf : Face f)
    (c : Coefficients) {r : Input → Rat} (hr : Num word r) (j : Nat) :
    Form (fun i => (block (f i) (c.birth (r i))).getD j .param) := by
  let σ := fun (i : Input) => extR (facetSlots (f i)) (r i)
  have hs (k : Nat) : Form (fun i => σ i k) := by
    by_cases h : k = 12
    · simp only [σ,extR,h,ite_true]
      exact .leaf hr
    · simp only [σ,extR,h,ite_false]
      exact hf.slots k
  let ts := birthTemplatesR c.b0 c.b1 c.b2
  have align (i : Input) : block (f i) (c.birth (r i)) = ts.map (fun e => e.subst (σ i)) :=
    (substituted _ _).symm
  simp only [align,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ts[j]? with
  | none => simp only [Option.map_none,Option.getD_none]; exact .param
  | some e => simp only [Option.map_some,Option.getD_some]; exact Form.subst σ hs e

theorem Face.children {f : Input → EFacet} (hf : Face f)
    (c : Coefficients) {r : Input → Rat} (hr : Num word r) :
    Triple (fun i => birthPoint (f i) (c.birth (r i))) ∧
    Triple (fun i => (side0 (f i) (c.birth (r i))).normal) ∧
    Triple (fun i => (side1 (f i) (c.birth (r i))).normal) ∧
    Triple (fun i => (side2 (f i) (c.birth (r i))).normal) := by
  have h := coordinates hf c hr
  exact ⟨⟨h 0,h 1,h 2⟩,⟨h 3,h 4,h 5⟩,⟨h 6,h 7,h 8⟩,⟨h 9,h 10,h 11⟩⟩

end Bridge.Emit.Fixed
