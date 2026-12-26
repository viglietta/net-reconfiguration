module

public import ConvexUnfolding.Nets.Validation.StrictHull
public import ConvexUnfolding.Polyhedron.CircuitBounds

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Transfer of strict supports from the reference to the squeezed body

Module `ConvexUnfolding.Nets.Validation.Transfer`.

**What is proved.**
* `orient_perturb`: moving four points by at most `e` per coordinate, from positions
  coordinatewise bounded by `B ≥ e`, changes the orientation (triple product of edge vectors)
  by at most `336·e·B²` (inherited `SectionC.CircuitBounds.Bounded` calculus).
* `orient_scaleZ`: scaling third coordinates by `s` scales every orientation by `s`.
* `strictTri_transfer`: a reference face with row gap `δ` (`GapTri`) is strictly supporting for
  physical points within `e` of the reference scaled to height `s`, provided `336·e·B² < s·δ`.
  This is the determinant argument of [FHT] Theorem V (there with `2^12 eps`).
* `hullCertificate_transfer`: a `GapCertificate` at the reference (gap rows, order, link
  cycles) and the same inequality give a `HullCertificate` for the physical points.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Val

open ConvexUnfolding.RationalArea ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionC.CircuitBounds

/-! ## 1. Coordinatewise bounds and the triple product -/

/-- Every coordinate of `v` is bounded by `M` in absolute value. -/
def VBounded (v : Q3) (M : Rat) : Prop := Bounded v.x M ∧ Bounded v.y M ∧ Bounded v.z M

theorem vbounded_sub {u v : Q3} {M N : Rat} (hu : VBounded u M) (hv : VBounded v N) :
    VBounded (sub3 u v) (M+N) :=
  ⟨bounded_sub _ _ _ _ hu.1 hv.1,bounded_sub _ _ _ _ hu.2.1 hv.2.1,bounded_sub _ _ _ _ hu.2.2 hv.2.2⟩

theorem vbounded_mono {u : Q3} {M N : Rat} (hu : VBounded u M) (h : M≤N) : VBounded u N :=
  ⟨bounded_mono _ _ _ hu.1 h,bounded_mono _ _ _ hu.2.1 h,bounded_mono _ _ _ hu.2.2 h⟩

/-- `|det(X,Y,Z)| ≤ 6abc` for coordinatewise bounds `a, b, c`. -/
theorem det3_bound {X Y Z : Q3} {a b c : Rat} (hX : VBounded X a) (hY : VBounded Y b)
    (hZ : VBounded Z c) : Bounded (det3 X Y Z) (6*(a*b*c)) := by
  obtain ⟨x1,x2,x3⟩ := hX
  obtain ⟨y1,y2,y3⟩ := hY
  obtain ⟨z1,z2,z3⟩ := hZ
  have t1 := bounded_mul _ _ _ _ (bounded_mul _ _ _ _ x2 y3) z1
  have t2 := bounded_mul _ _ _ _ (bounded_mul _ _ _ _ x3 y2) z1
  have t3 := bounded_mul _ _ _ _ (bounded_mul _ _ _ _ x3 y1) z2
  have t4 := bounded_mul _ _ _ _ (bounded_mul _ _ _ _ x1 y3) z2
  have t5 := bounded_mul _ _ _ _ (bounded_mul _ _ _ _ x1 y2) z3
  have t6 := bounded_mul _ _ _ _ (bounded_mul _ _ _ _ x2 y1) z3
  unfold Bounded at *
  unfold det3 dot3 cross3
  constructor <;> grind

theorem vbounded_of_near {A A' : Q3} {d r : Rat} (hd : VBounded (sub3 A A') d) (hr : VBounded A' r) :
    VBounded A (d+r) := by
  refine ⟨?_,?_,?_⟩
  · have := bounded_add _ _ _ _ hd.1 hr.1
    have e1 : A.x=(sub3 A A').x+A'.x := by unfold sub3; grind
    rw [e1]; exact this
  · have := bounded_add _ _ _ _ hd.2.1 hr.2.1
    have e1 : A.y=(sub3 A A').y+A'.y := by unfold sub3; grind
    rw [e1]; exact this
  · have := bounded_add _ _ _ _ hd.2.2 hr.2.2
    have e1 : A.z=(sub3 A A').z+A'.z := by unfold sub3; grind
    rw [e1]; exact this

theorem det3_diff (A B C A' B' C' : Q3) :
    det3 A B C-det3 A' B' C'=det3 (sub3 A A') B C+det3 A' (sub3 B B') C+det3 A' B' (sub3 C C') := by
  unfold det3 dot3 cross3 sub3; grind

/-- **Perturbation of an orientation.** Moving each of four points by at most `e` per coordinate,
from positions bounded by `B` (with `e ≤ B`), changes the orientation by at most `336·e·B²`. -/
theorem orient_perturb (P Q R X P' Q' R' X' : Q3) (e B : Rat)
    (hP : VBounded (sub3 P P') e) (hQ : VBounded (sub3 Q Q') e) (hR : VBounded (sub3 R R') e)
    (hX : VBounded (sub3 X X') e)
    (bP : VBounded P' B) (bQ : VBounded Q' B) (bR : VBounded R' B) (bX : VBounded X' B)
    (heB : e≤B) : Bounded (orient P Q R X-orient P' Q' R' X') (336*e*B*B) := by
  unfold orient
  rw [det3_diff]
  have he0 : 0≤e := bounded_nonnegative _ _ hP.1
  -- differences of edge vectors
  have dA : VBounded (sub3 (sub3 Q P) (sub3 Q' P')) (e+e) := by
    have h := vbounded_sub hQ hP
    have eq : sub3 (sub3 Q P) (sub3 Q' P')=sub3 (sub3 Q Q') (sub3 P P') := by
      unfold sub3; simp only [Q3.mk.injEq]; exact ⟨by grind,by grind,by grind⟩
    rw [eq]; exact h
  have dB : VBounded (sub3 (sub3 R P) (sub3 R' P')) (e+e) := by
    have h := vbounded_sub hR hP
    have eq : sub3 (sub3 R P) (sub3 R' P')=sub3 (sub3 R R') (sub3 P P') := by
      unfold sub3; simp only [Q3.mk.injEq]; exact ⟨by grind,by grind,by grind⟩
    rw [eq]; exact h
  have dC : VBounded (sub3 (sub3 X P) (sub3 X' P')) (e+e) := by
    have h := vbounded_sub hX hP
    have eq : sub3 (sub3 X P) (sub3 X' P')=sub3 (sub3 X X') (sub3 P P') := by
      unfold sub3; simp only [Q3.mk.injEq]; exact ⟨by grind,by grind,by grind⟩
    rw [eq]; exact h
  have rB : VBounded (sub3 R' P') (B+B) := vbounded_sub bR bP
  have rA : VBounded (sub3 Q' P') (B+B) := vbounded_sub bQ bP
  have pB : VBounded (sub3 R P) (4*B) := vbounded_mono (vbounded_of_near dB rB) (by grind)
  have pC : VBounded (sub3 X P) (4*B) := vbounded_mono (vbounded_of_near dC (vbounded_sub bX bP)) (by grind)
  have t1 := det3_bound dA pB pC
  have t2 := det3_bound rA dB pC
  have t3 := det3_bound rA rB dC
  have hs := bounded_add _ _ _ _ (bounded_add _ _ _ _ t1 t2) t3
  apply bounded_mono _ _ _ hs
  grind


/-! ## 2. Transfer of strict supports from the reference to the squeezed body -/

/-- The reference point at height scale `s`: `(x, y, s·z)`. -/
def scaleZ (s : Rat) (p : Q3) : Q3 := ⟨p.x,p.y,s*p.z⟩

theorem orient_scaleZ (s : Rat) (p q r x : Q3) :
    orient (scaleZ s p) (scaleZ s q) (scaleZ s r) (scaleZ s x)=s*orient p q r x := by
  unfold orient det3 dot3 cross3 sub3 scaleZ; grind

/-- Strict support with an explicit gap `δ` (every off-face row is `≥ δ`, or every one `≤ -δ`). -/
def GapTri (vs : List Q3) (a b c : Nat) (δ : Rat) : Prop :=
  (∀ x, x<vs.length → x≠a → x≠b → x≠c → δ≤ori vs a b c x) ∨
  (∀ x, x<vs.length → x≠a → x≠b → x≠c → ori vs a b c x≤-δ)

/-- **Sign transfer ([FHT] Theorem V, proof).** If the physical points are within `e` per
coordinate of the reference points scaled to height `s`, the scaled reference points are bounded
by `B ≥ e`, and the reference row gap `δ` satisfies `336·e·B² < s·δ`, then each reference face
with gap `δ` is strictly supporting for the physical points. -/
theorem strictTri_transfer (ref phys : List Q3) (hlen : phys.length=ref.length) (s e B δ : Rat)
    (hs : 0<s)
    (hnear : ∀ v, v<ref.length → VBounded (sub3 (pointAt phys v) (scaleZ s (pointAt ref v))) e)
    (hbox : ∀ v, v<ref.length → VBounded (scaleZ s (pointAt ref v)) B) (heB : e≤B)
    (hgap : 336*e*B*B<s*δ) (a b c : Nat) (ha : a<ref.length) (hb : b<ref.length)
    (hc : c<ref.length) (hg : GapTri ref a b c δ) : StrictTri phys a b c := by
  have key : ∀ x, x<ref.length →
      Bounded (ori phys a b c x-s*ori ref a b c x) (336*e*B*B) := by
    intro x hx
    have h := orient_perturb _ _ _ _ _ _ _ _ e B (hnear a ha) (hnear b hb) (hnear c hc) (hnear x hx)
      (hbox a ha) (hbox b hb) (hbox c hc) (hbox x hx) heB
    unfold ori; rw [←orient_scaleZ]; exact h
  unfold StrictTri
  rw [hlen]
  rcases hg with h | h
  · left
    intro x hx h1 h2 h3
    have k := key x hx
    have g := h x hx h1 h2 h3
    have m := Rat.mul_nonneg (show (0:Rat)≤s by grind) (show 0≤ori ref a b c x-δ by grind)
    unfold Bounded at k
    grind
  · right
    intro x hx h1 h2 h3
    have k := key x hx
    have g := h x hx h1 h2 h3
    have m := Rat.mul_nonneg (show (0:Rat)≤s by grind) (show 0≤-δ-ori ref a b c x by grind)
    unfold Bounded at k
    grind

/-- A hull certificate at the reference with a uniform row gap `δ`. -/
def GapCertificate (ref : List Q3) (fs : List FacetLabel) (δ : Rat) : Prop :=
  4≤ref.length ∧ fs.Pairwise FacetOrder.Lex ∧
    (∀ f, f∈fs → f.a<f.b ∧ f.b<f.c ∧ f.c<ref.length ∧ GapTri ref f.a f.b f.c δ) ∧
    ∀ a, a<ref.length → ∃ cyc, LinkCycle fs a cyc

/-- **Certificate transfer.** A gap certificate at the reference, plus the perturbation
inequality, gives a hull certificate for the physical points (the combinatorial parts — order
and link cycles — are unchanged). -/
theorem hullCertificate_transfer (ref phys : List Q3) (fs : List FacetLabel) (hlen : phys.length=ref.length)
    (s e B δ : Rat) (hs : 0<s)
    (hnear : ∀ v, v<ref.length → VBounded (sub3 (pointAt phys v) (scaleZ s (pointAt ref v))) e)
    (hbox : ∀ v, v<ref.length → VBounded (scaleZ s (pointAt ref v)) B) (heB : e≤B)
    (hgap : 336*e*B*B<s*δ) (hcert : GapCertificate ref fs δ) : HullCertificate phys fs := by
  obtain ⟨h4,hlex,hf,hlink⟩ := hcert
  refine ⟨by rw [hlen]; exact h4,hlex,?_,fun a ha => hlink a (by rw [←hlen]; exact ha)⟩
  intro f hmem
  obtain ⟨h1,h2,h3,hg⟩ := hf f hmem
  exact ⟨h1,h2,by rw [hlen]; exact h3,
    strictTri_transfer ref phys hlen s e B δ hs hnear hbox heB hgap f.a f.b f.c (by omega) (by omega)
      h3 hg⟩

end ConvexUnfolding.SectionI.Val
