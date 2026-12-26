module

public import ConvexUnfolding.Nets.Body.SizeSplit

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Register-level bit bounds at `u = s²`: statements of the CON/SB split and their assembly

Module `ConvexUnfolding.Nets.Body.RegisterBounds`, namespace `ConvexUnfolding.SectionI.Con`.

* `Expr.AllSub P e`: `P` holds at `e` and at every subexpression.
* `facetExprs f`: the twelve coordinate circuits of `f` and `physicalArea f`.
* `RegBound B u e`: every subexpression `e'` of `e` has `ratBits (value u e') ≤ B`.
* `RegBitsFixed c d` (CON's obligation) and `RegBitsSource c d` (SB's obligation): bounds
  `c·(k + n²) + d`, `n = |x| + H x`, for the reference-order fixed facets resp. the source fan.
* `RegBitsStatement`: the same bound for every facet of `reference H x`; **`regBits_of_split`** (proved).

Neither obligation is proved here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con

open ConvexUnfolding.SectionC ConvexUnfolding.SectionD
open ConvexUnfolding.SectionC.LiteralStellarBirth ConvexUnfolding.SectionC.FixedGuardData
open ConvexUnfolding.SectionC.LiteralBodyCertificate
open ConvexUnfolding.SectionC.ReferenceEmission
open ConvexUnfolding.SectionC.PairedHistory (Cell)
open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionD.SourceReferenceSplice (splice splice_mem)
open ConvexUnfolding.SectionC.SourceRootedFan (macroSourceFan)
open ConvexUnfolding.SectionB.FiniteSchedule (reliefExponent compressionBits)
open ConvexUnfolding.SectionC.DyadicBounds (power)
open ConvexUnfolding.SectionI.Interface (W srcN srcT)

/-- `P` at `e` and at every subexpression of `e`. -/
def Expr.AllSub (P : Expr → Prop) : Expr → Prop
  | .const q => P (.const q)
  | .param => P .param
  | .neg a => P (.neg a) ∧ Expr.AllSub P a
  | .add a b => P (.add a b) ∧ Expr.AllSub P a ∧ Expr.AllSub P b
  | .mul a b => P (.mul a b) ∧ Expr.AllSub P a ∧ Expr.AllSub P b
  | .inv a => P (.inv a) ∧ Expr.AllSub P a

/-- The circuits of a facet: twelve coordinates and the physical area. -/
def facetExprs (f : EFacet) : List Expr :=
  [f.p0.x,f.p0.y,f.p0.z,f.p1.x,f.p1.y,f.p1.z,f.p2.x,f.p2.y,f.p2.z,f.normal.x,f.normal.y,f.normal.z,
    physicalArea f]

/-- Every register of `e` has at most `B` bits at `u`. -/
def RegBound (B : Nat) (u : Rat) (e : Expr) : Prop :=
  Expr.AllSub (fun e' => ratBits (PointwiseEvaluation.value u e')≤B) e

/-- CON's obligation: registers of the reference-order fixed facets. -/
def RegBitsFixed (c d : Nat) : Prop :=
  ∀ x src (H : W → Nat), BinarySource.parse x=some src → ∀ o, reference H x=some o →
    ∀ (cs : List Cell) (hlen : cs.length=1798),
      CyclicHistory.history (MacroCircuitLift.facets o.environment)
        (fixedActions (relief (srcN x) (srcT x) (1/power (reliefExponent (H x)))))=some (cs.map Cell.facet) →
      ∀ k : Nat, ∀ g, g∈(referenceCells cs hlen).map Cell.facet → ∀ e, e∈facetExprs g →
        RegBound (c*(k+(x.length+H x)^2)+d) (squeezeOf k*squeezeOf k) e

/-- SB's obligation: registers of the source fan. -/
def RegBitsSource (c d : Nat) : Prop :=
  ∀ x src (H : W → Nat), BinarySource.parse x=some src → ∀ o, reference H x=some o →
    ∀ k : Nat, ∀ g, g∈macroSourceFan o.environment o.compiled.target (compressionBits (H x)) o.compiled.weights
        (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length (compressionBits (H x))) →
      ∀ e, e∈facetExprs g → RegBound (c*(k+(x.length+H x)^2)+d) (squeezeOf k*squeezeOf k) e

/-- The register-level statement for REG. -/
def RegBitsStatement : Prop :=
  ∃ c d : Nat, ∀ x src (H : W → Nat), BinarySource.parse x=some src → ∀ o, reference H x=some o →
    ∀ k : Nat, ∀ g, g∈o.facets → ∀ e, e∈facetExprs g →
      RegBound (c*(k+(x.length+H x)^2)+d) (squeezeOf k*squeezeOf k) e

theorem allSub_mono {P Q : Expr → Prop} (hPQ : ∀ e, P e → Q e) : ∀ e, Expr.AllSub P e → Expr.AllSub Q e
  | .const _, h => hPQ _ h
  | .param, h => hPQ _ h
  | .neg a, h => ⟨hPQ _ h.1,allSub_mono hPQ a h.2⟩
  | .add a b, h => ⟨hPQ _ h.1,allSub_mono hPQ a h.2.1,allSub_mono hPQ b h.2.2⟩
  | .mul a b, h => ⟨hPQ _ h.1,allSub_mono hPQ a h.2.1,allSub_mono hPQ b h.2.2⟩
  | .inv a, h => ⟨hPQ _ h.1,allSub_mono hPQ a h.2⟩

theorem regBound_mono {B C : Nat} (u : Rat) (e : Expr) (h : RegBound B u e) (hBC : B≤C) : RegBound C u e :=
  allSub_mono (fun _ h' => Nat.le_trans h' hBC) e h

/-- **Assembly of the register-level bound** from the CON/SB split. -/
theorem regBits_of_split (c1 d1 c2 d2 : Nat) (hfix : RegBitsFixed c1 d1) (hsrc : RegBitsSource c2 d2) :
    RegBitsStatement := by
  refine ⟨c1+c2,d1+d2,?_⟩
  intro x src H hx o hr k g hg e he
  have hxi := ReliefSelection.reliefParameter_bounds (H x)
  obtain ⟨cs,hlen,_,hcyc,_,_,hsplice⟩ :=
    reference_decomposition x src hx (compressionBits (H x)) (1/power (reliefExponent (H x))) o hr
  have hle1 : c1*(k+(x.length+H x)^2)+d1≤(c1+c2)*(k+(x.length+H x)^2)+(d1+d2) := by
    rw [Nat.add_mul]; omega
  have hle2 : c2*(k+(x.length+H x)^2)+d2≤(c1+c2)*(k+(x.length+H x)^2)+(d1+d2) := by
    rw [Nat.add_mul]; omega
  rw [hsplice,splice_mem] at hg
  rcases hg with hs|hf
  · exact regBound_mono _ _ (hsrc x src H hx o hr k g hs e he) hle2
  · exact regBound_mono _ _ (hfix x src H hx o hr cs hlen hcyc k g (List.mem_of_mem_drop hf) e he) hle1

end ConvexUnfolding.SectionI.Con
