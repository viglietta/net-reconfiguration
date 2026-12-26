module
public import ConvexUnfolding.Nets.Body.TemplateAll
public import ConvexUnfolding.Nets.Body.SizeBounds
public import ConvexUnfolding.Nets.Body.AbsAnnotate
public import ConvexUnfolding.Nets.Heights.RowCompiler
public import ConvexUnfolding.Nets.Fibers.HSchedule
public import ConvexUnfolding.Nets.Fibers.CutHolonomy
public import ConvexUnfolding.Polyhedron.DyadicBounds

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A uniform binary bound for the curvature sum on any upper cut

The coordinate bit count bounds each two-gradient determinant independently
of face shape. The number of vertices and the lengths of their stars enter
only as multiplicative factors.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.RootMass
open Lean.Grind Std
open ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib.Hol (lsum)

theorem height_upper {k : Nat} {q : Rat} (h : Height k q) : q≤power k := by
  have hr := (Con.bounded_rabs q).2
  rw [Con.rabs_eq_natAbs_div] at hr
  have hd : (1:Rat)≤(q.den:Rat) := Rat.natCast_le_natCast.mpr q.den_pos
  have hnum : (q.num.natAbs:Rat)≤power k := by
    change _ ≤ (2:Rat)^k
    exact_mod_cast h.1
  apply Rat.le_trans hr
  have hh := Rat.mul_le_mul_of_nonneg_left hd (power_nonneg k)
  apply Classical.byContradiction
  intro h
  have hgt : power k < (q.num.natAbs : Rat)/(q.den : Rat) := by grind
  have := (Rat.lt_div_iff (Rat.natCast_pos.mpr q.den_pos)).mp hgt
  grind

def CoordinatesBounded (P : Nat → Q2) (H : Nat → Rat) (C v : Nat) : Prop :=
  Height C (P v).1 ∧ Height C (P v).2 ∧ Height C (H v)

theorem reference_coordinates (o : SectionD.BinarySourceAssembly.Output) (v : Nat) (hv : v<Con.vertexCount o) :
    CoordinatesBounded (refP o) (refH o) (Con.Cv o) v := by
  obtain ⟨hx,hy,hz⟩ := Con.ratBits_le_Cv o v hv
  exact ⟨Con.height_of_ratBits _ _ hx,Con.height_of_ratBits _ _ hy,Con.height_of_ratBits _ _ hz⟩

theorem gradient_binary (P : Nat → Q2) (H : Nat → Rat) (C : Nat) (f : Nat × Nat × Nat)
    (h0 : CoordinatesBounded P H C f.1) (h1 : CoordinatesBounded P H C f.2.1)
    (h2 : CoordinatesBounded P H C f.2.2) :
    Height (16*C+10) (gradient P H f).1 ∧ Height (16*C+10) (gradient P H f).2 := by
  have u0 := height_sub h1.1 h0.1
  have u1 := height_sub h1.2.1 h0.2.1
  have v0 := height_sub h2.1 h0.1
  have v1 := height_sub h2.2.1 h0.2.1
  have x := height_sub h1.2.2 h0.2.2
  have y := height_sub h2.2.2 h0.2.2
  have d := height_sub (height_mul u0 v1) (height_mul u1 v0)
  have a := height_div (height_sub (height_mul x v1) (height_mul y u1)) d
  have b := height_div (height_sub (height_mul u0 y) (height_mul v0 x)) d
  exact ⟨height_mono a (by omega),height_mono b (by omega)⟩

theorem curvature_row_bound (C : Nat) (g h : Q2)
    (hg : Height (16*C+10) g.1 ∧ Height (16*C+10) g.2)
    (hh : Height (16*C+10) h.1 ∧ Height (16*C+10) h.2) :
    det2 g h/2 ≤ power (64*C+42) := by
  apply height_upper
  apply height_mono (height_div (height_sub (height_mul hg.1 hh.2) (height_mul hg.2 hh.1)) height_two)
  omega

theorem sum_bound (l : List Nat) (f : Nat → Rat) (k : Rat) (h : ∀ v∈l, f v ≤ k) :
    lsum l f ≤ (l.length:Rat)*k := by
  induction l with
  | nil => simp [lsum]
  | cons a l ih =>
    have h0 := h a List.mem_cons_self
    have ht := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [SectionI.Fib.Hol.lsum_cons,List.length_cons,Rat.natCast_add]
    grind

def massExponent (C N : Nat) : Nat :=
  64*C+42+2*SectionB.FiniteSchedule.bitLength (1799+2*N)

theorem mass_budget (C N : Nat) (S : List Nat) (nb : Nat → List Nat)
    (k : Nat → Rat) (rows : Nat → Nat → Rat) (hs : S.length≤901+N)
    (hn : ∀ z∈S, (nb z).length≤901+N)
    (hk : ∀ z∈S, k z=lsum (nb z) (rows z))
    (hr : ∀ z∈S, ∀ w∈nb z, rows z w≤power (64*C+42)) :
    lsum S k ≤ power (massExponent C N) := by
  let L := SectionB.FiniteSchedule.bitLength (1799+2*N)
  let K := power (64*C+42)
  have h0 : 0≤K := power_nonneg _
  have hcount (n : Nat) (h : n≤901+N) : (n:Rat)≤power L := by
    have he : n≤2^L := Nat.le_trans (show n≤1799+2*N by omega)
      (Nat.le_of_lt (Fib.HSchedule.lt_two_pow_bitLength _))
    unfold power
    exact_mod_cast he
  have single (z : Nat) (hz : z∈S) : k z≤power L*K := by
    rw [hk z hz]
    exact Rat.le_trans (sum_bound _ _ _ (hr z hz))
      (Rat.mul_le_mul_of_nonneg_right (hcount _ (hn z hz)) h0)
  have h := Rat.le_trans (sum_bound S k _ single) (Rat.mul_le_mul_of_nonneg_right (hcount _ hs)
    (Rat.mul_nonneg (power_nonneg L) h0))
  rw [show massExponent C N=L+(L+(64*C+42)) by unfold massExponent L; omega,power_add,power_add L]
  exact h

#print axioms gradient_binary
#print axioms mass_budget
end ConvexUnfolding.SectionK.RootMass
