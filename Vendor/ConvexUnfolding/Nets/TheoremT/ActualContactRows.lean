module

public import ConvexUnfolding.Nets.TheoremT.ContactRows
public import ConvexUnfolding.Nets.TheoremT.ActualSourceRows

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Actual source contact rows and the physical first-order reserve

Actual record indices and exterior table indices are kept separate. The table
field uses actual source aggregates; only the quantitative comparison uses
the nominal field. Its error is below the unchanged physical `muStar` reserve.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionC.CircuitBounds ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.SourceMassBounds ConvexUnfolding.SectionC.SourcePrecisionBudget
open ConvexUnfolding.SectionB.FiniteSchedule

theorem source_row_eq_D1 (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (s0 s : Rat) (m0 m : Q2) (i j f g : Nat) (r : Row) (wa wb wc : Rat × Rat × Rat)
    (hcontact : carry (Lay j) wc=carry (Lay i) wa)
    (hdirection : sub (carry (Lay i) wb) (carry (Lay i) wa)=r.2.2)
    (hleft : carry (cornerTri V i) wa=sourceValue P H N e s0 s m0 m f r.1)
    (hright : carry (cornerTri V j) wc=sourceValue P H N e s0 s m0 m g r.2.1) :
    Dval Lay i j wa wb wc=0 ∧ D1val Lay V i j wa wb wc=sourceRow P H N e s0 s m0 m f g r := by
  obtain ⟨h0,h1⟩ := contact_determinants Lay V i j wa wb wc hcontact
  refine ⟨h0,?_⟩
  rw [h1,hdirection,hleft,hright]
  rfl

/-- Actual/table scaling preserves the source row even when the record order
and table face order differ. -/
theorem actual_source_contact_row (d : Rat) (hd : d≠0) (F : Nat) (parent : Nat → Nat)
    (left right : Nat → Fin 3) (Lay : Nat → Triangle Rat) (Hgt : Nat → Fin 3 → Rat)
    (U W : Nat → Fin 3 → Point Rat)
    (ht : TreeGlued F parent left right Lay) (hn : ∀ q, q<F → Nondegenerate (Lay q))
    (hU : FirstOrderField F parent left right Lay Hgt U)
    (hW : FirstOrderField F parent left right (scaleLayout d Lay) Hgt W)
    (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (s0 s : Rat) (m0 m : Q2) (i j f g : Nat) (hi : i<F) (hj : j<F)
    (r : Row) (wa wb wc : Rat × Rat × Rat) (ha : Bary wa) (hb : Bary wb) (hc : Bary wc)
    (hcontact : carry (scaleLayout d Lay j) wc=carry (scaleLayout d Lay i) wa)
    (hdirection : sub (carry (scaleLayout d Lay i) wb) (carry (scaleLayout d Lay i) wa)=r.2.2)
    (hleft : carry (cornerTri W i) wa=sourceValue P H N e s0 s m0 m f r.1)
    (hright : carry (cornerTri W j) wc=sourceValue P H N e s0 s m0 m g r.2.1) :
    Dval Lay i j wa wb wc=0 ∧ D1val Lay U i j wa wb wc=sourceRow P H N e s0 s m0 m f g r := by
  obtain ⟨h0,h1⟩ := source_row_eq_D1 (scaleLayout d Lay) W P H N e s0 s m0 m i j f g r wa wb wc
    hcontact hdirection hleft hright
  rw [Dval_scale] at h0
  have hz : Dval Lay i j wa wb wc=0 := by grind
  refine ⟨hz,?_⟩
  rw [D1_table_model_field d hd 0 F parent left right Lay Hgt U W ht hn hU hW.1 hW.2
    i j hi hj wa wb wc ha hb hc hz]
  exact h1

/-- The source comparison is an error estimate for the actual D1 determinant,
once the exact geometric row correspondence has been proved. -/
theorem D1_emitted_row_error (Lay : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool) (hP : FootprintAt P N)
    (s0 s nu E : Rat) (m0 m : Q2) (hE : 0≤E)
    (hs0 : Bounded (s0-nu) E) (hs : Bounded (s-3*nu) E)
    (hm0 : Box (sub2 m0 (scale2 s0 circumC)) (E/4))
    (hm : Box (sub2 m (scale2 s circumC)) (E/4))
    (i j f g : Nat) (r : Row) (wa wb wc : Rat × Rat × Rat)
    (hr : IsRow P N e f g r)
    (hrow : D1val Lay U i j wa wb wc=sourceRow P H N e s0 s m0 m f g r) :
    Bounded (D1val Lay U i j wa wb wc-rowValue P H nu circumC N e f g r) (1984*E) := by
  rw [hrow]
  exact emitted_sourceRow_error P H N e hP s0 s nu E m0 m hE hs0 hs hm0 hm f g r hr

theorem muStar_le_quarter (J L N T : Nat) : Fib.FwdN.muStar J L N T≤radius J/4 := by
  have he : (1:Rat)/power (J+2)=radius J/4 := by
    change radius (J+2)=radius J/4
    rw [ConvexUnfolding.SectionC.SourcePrecisionBudget.radius_add]
    have h2 : radius 2=(1:Rat)/4 := by decide +kernel
    rw [h2]
    grind
  unfold Fib.FwdN.muStar
  calc
    _≤1/power (J+2) := Std.min_le_left
    _=radius J/4 := he

/-- The positive and negative row tests survive source error with the literal
`muStar` reserve required by the physical forward consumers. -/
theorem row_reserve_transport1984 (N T H : Nat) (hT : 0<T) (actual nominal : Rat)
    (he : Bounded (actual-nominal) (1984*massBudget T (compressionBits H))) :
    (radius (rowGapExponent H)≤nominal →
      Fib.FwdN.muStar (rowGapExponent H) (compressionBits H) N T<actual) ∧
    (nominal≤-radius (rowGapExponent H) →
      actual < -Fib.FwdN.muStar (rowGapExponent H) (compressionBits H) N T) := by
  obtain ⟨hp,hn⟩ := row_gap_transport1984 T H hT actual nominal he
  have hb := muStar_le_quarter (rowGapExponent H) (compressionBits H) N T
  have hpos := radius_pos (rowGapExponent H)
  constructor
  · intro h
    have hh := hp h
    grind
  · intro h
    have hh := hn h
    grind

#print axioms actual_source_contact_row
#print axioms D1_emitted_row_error
#print axioms row_reserve_transport1984
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
