module

public import ConvexUnfolding.Nets.TheoremT.Transfer
public import ConvexUnfolding.Nets.TheoremT.FirstOrder

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Theorem T: Lemmas T1 + T3 by shape ratios (corner expansion of a developed tree)

Module `ConvexUnfolding.Nets.TheoremT.Corners`, namespace `ConvexUnfolding.SectionI.TheoremT`.

Two glued developments of one tree: the flat layout `Lay` (ratios `z i`) and a development `X` of the body
(ratios `z' i`), normalised so that the root corner and the root hinge vector coincide (`X` is the image of
the candidate under W's similarity, `normal_*`). The per-face **additive ratio expansion**
`z' i = z i + t·η i + σ i` is the only analytic input. Everything is rational and square-root free; it
uses W's `hinge_taylor` and `corner_position`.

Defined: `ind`, `cinv`, edge factors `wf`, first-order edge factors `zetaF`, remainders `rhoF`,
hinge first-order sums `Sf`, the **explicit first-order field** `tfield` (corner values; a sum over
ancestors).

Proved:

* `tfield_glued`: `tfield` is continuous across every hinge (`FieldGlued`), exactly;
* `piece_bound`: one developed edge piece `cornerZ(z') h'` against `cornerZ(z) h + t·(first order)`;
* `hinge_err`: `n1 (h' i − h i − t h i S i) ≤ 2 n1(h i)·R` (from W's `hinge_taylor` after cancelling the
  root hinge, `n1_mul_ge`);
* **`corner_expansion`**: `CornerExp X Lay tfield t E i` for every face `i < F`, with the explicit
  `E = (D+1)·(Zc·Eh + (t Hη + Hσ)(t Hh D Z + Eh) + Hσ Hh)`, `Eh = 2 Hh ((D(tZ+B))² + D B)`, where
  `D` bounds the depth, `Hh` the layout hinge vectors, `Zc` the corner offsets, `Hη, Hσ` the ratio
  expansion, `Z, B` the first-order / remainder edge factors;
W's similarity normalisation (`normal_tree`, `normal_ratio`, `normal_root_a`, `normal_root_h`) is in
`ConvexUnfolding.Nets.TheoremT.TheoremT`; the strain property of `tfield` (`tfield_strain`) is in `ConvexUnfolding.Nets.TheoremT.Strain`.

Combined with `ConvexUnfolding.Nets.TheoremT.Transfer.transfer_T` this is FHT Theorem T's first inequality for the
normalised candidate, with `D1` computed from `tfield` (`TheoremT.theoremT_normalised`).
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.AffineNormalization ConvexUnfolding.SectionI.PropW

/-! ### Complex helpers -/

/-- `1` on the apex index, `0` on the hinge corners. -/
def ind (k : Fin 3) : Rat := if k.val=2 then 1 else 0

/-- Complex inverse. -/
def cinv (w : Point Rat) : Point Rat := (w.1/sq w, -w.2/sq w)

theorem cmul_cinv (w : Point Rat) (hw : sq w≠0) : cmul w (cinv w)=one := by
  have hs : sq w=w.1*w.1+w.2*w.2 := rfl
  have k := Rat.mul_inv_cancel (sq w) hw
  unfold cmul hinge cinv one
  apply Prod.ext
  · show w.1*(w.1/sq w)-w.2*(-w.2/sq w)=1
    simp only [Rat.div_def]; rw [hs] at k; grind
  · show w.1*(-w.2/sq w)+w.2*(w.1/sq w)=0
    simp only [Rat.div_def]; grind

theorem ind_abs (k : Fin 3) : (ind k).abs ≤ 1 := by
  unfold ind; split
  · rw [Rat.abs_of_nonneg (by decide)]; exact Rat.le_refl
  · rw [Rat.abs_zero]; decide

theorem n1_ind_le (k : Fin 3) (x : Point Rat) : n1 (smul (ind k) x) ≤ n1 x := by
  have h := n1_smul_le (ind k) x
  have := Rat.mul_le_mul_of_nonneg_right (ind_abs k) (n1_nonneg x)
  grind

theorem cornerZ_expand (z z' : Point Rat) (k : Fin 3) :
    cornerZ z' k=add (cornerZ z k) (smul (ind k) (sub z' z)) := by
  have hk : k.val=0 ∨ k.val=1 ∨ k.val=2 := by omega
  unfold cornerZ ind
  rcases hk with h | h | h <;> simp only [h] <;> simp <;>
    (simp only [add, smul, sub, one]; apply Prod.ext <;> simp only [] <;> grind)

theorem cornerZ_zero (z : Point Rat) : cornerZ z 0=(0,0) := rfl
theorem cornerZ_one (z : Point Rat) : cornerZ z 1=one := rfl
theorem ind_zero : ind 0=0 := rfl
theorem ind_one : ind 1=0 := rfl

theorem abs_sq (x : Rat) : x.abs*x.abs=x*x := by
  unfold Rat.abs; split <;> grind

theorem n1_sq_le (x : Point Rat) : n1 x*n1 x ≤ 2*sq x := by
  have e1 := abs_sq x.1; have e2 := abs_sq x.2
  have h := square_nonnegative (x.1.abs-x.2.abs)
  unfold n1 sq dot; grind

theorem sq_le_n1 (x : Point Rat) : sq x ≤ n1 x*n1 x := by
  have e1 := abs_sq x.1; have e2 := abs_sq x.2
  have h := Rat.mul_nonneg (abs_nonneg' x.1) (abs_nonneg' x.2)
  unfold n1 sq dot; grind

theorem sq_cmul (u v : Point Rat) : sq (cmul u v)=sq u*sq v := by
  unfold sq dot cmul hinge; simp only []; grind

theorem sq_nonneg' (x : Point Rat) : 0 ≤ sq x := by
  have a := square_nonnegative x.1; have b := square_nonnegative x.2
  unfold sq dot; grind

theorem le_of_sq_le (A B : Rat) (hB : 0 ≤ B) (h : A*A ≤ B*B) : A ≤ B := by
  by_cases hc : A ≤ B
  · exact hc
  · have hlt : B<A := by grind
    have hApos : 0<A := by grind
    have k1 : B*B ≤ B*A := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hlt) hB
    have k2 : B*A<A*A := Rat.mul_lt_mul_of_pos_right hlt hApos
    grind

/-- `(n1 u)(n1 v) ≤ 2 n1 (u v)`. -/
theorem n1_mul_ge (u v : Point Rat) : n1 u*n1 v ≤ 2*n1 (cmul u v) := by
  have pu := n1_sq_le u; have pv := n1_sq_le v
  have q := sq_le_n1 (cmul u v)
  rw [sq_cmul] at q
  have su := sq_nonneg' u; have sv := sq_nonneg' v
  have nu := n1_nonneg u; have nv := n1_nonneg v
  have P0 := Rat.mul_nonneg nu nu
  have Q0 := Rat.mul_nonneg nv nv
  have k1 := Rat.mul_le_mul_of_nonneg_right pu Q0
  have k2 := Rat.mul_le_mul_of_nonneg_left pv (show 0 ≤ 2*sq u by grind)
  apply le_of_sq_le _ _ (by have := n1_nonneg (cmul u v); grind)
  have e : n1 u*n1 v*(n1 u*n1 v)=(n1 u*n1 u)*(n1 v*n1 v) := by grind
  rw [e]
  grind

/-- Cancel a nonzero complex factor in an `n1` bound. -/
theorem n1_cancel (y e : Point Rat) (M : Rat) (hy : 0<n1 y) (h : n1 (cmul y e) ≤ n1 y*M) :
    n1 e ≤ 2*M := by
  have k := n1_mul_ge y e
  have k2 : n1 y*n1 e ≤ n1 y*(2*M) := by grind
  have hM : 0 ≤ M := by
    by_cases hc : 0 ≤ M
    · exact hc
    · have : n1 y*M<0 := by
        have := Rat.mul_lt_mul_of_pos_left (show M<0 by grind) hy
        grind
      have := n1_nonneg (cmul y e); grind
  by_cases hc : n1 e ≤ 2*M
  · exact hc
  · have := Rat.mul_lt_mul_of_pos_left (show 2*M<n1 e by grind) hy
    grind

/-! ### The tree data -/

section Tree
variable (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
  (Lay : Nat → Triangle Rat) (z η : Nat → Point Rat)

/-- Layout edge factor of the hinge of face `i`. -/
def wf (i : Nat) : Point Rat := edgeFactor (z (parent i)) (left i) (right i)

/-- Coefficient of the apex in the edge factor. -/
def czf (i : Nat) : Rat := ind (right i)-ind (left i)

/-- First-order relative change of the edge factor (zero outside `0 < i < F`). -/
def zetaF (i : Nat) : Point Rat :=
  if 0<i ∧ i<F then cmul (cinv (wf parent left right z i)) (smul (czf left right i) (η (parent i))) else (0,0)

/-- First-order relative change of the hinge vector of face `i`. -/
def Sf (i : Nat) : Point Rat := csum ((anc parent i i).map (zetaF F parent left right z η))

/-- First-order term of the edge piece leading to face `j`. -/
def pieceV (zp ηp hp Sp : Point Rat) (l : Fin 3) : Point Rat :=
  add (cmul (cornerZ zp l) (cmul hp Sp)) (smul (ind l) (cmul ηp hp))

/-- The first-order value at the first corner of face `i`: a sum over ancestors. -/
def vA (i : Nat) : Point Rat :=
  csum ((anc parent i i).map fun j =>
    pieceV (z (parent j)) (η (parent j)) (hingeVec Lay (parent j)) (Sf F parent left right z η (parent j)) (left j))

/-- **The explicit first-order field** (values at the corners of `Lay i`). -/
def tfield (i : Nat) (k : Fin 3) : Point Rat :=
  add (vA F parent left right Lay z η i)
    (pieceV (z i) (η i) (hingeVec Lay i) (Sf F parent left right z η i) k)

theorem pieceV_zero (zp ηp hp Sp : Point Rat) : pieceV zp ηp hp Sp 0=(0,0) := by
  unfold pieceV; rw [cornerZ_zero, ind_zero]
  unfold add cmul hinge smul; apply Prod.ext <;> simp only [] <;> grind

theorem pieceV_one (zp ηp hp Sp : Point Rat) : pieceV zp ηp hp Sp 1=cmul hp Sp := by
  unfold pieceV; rw [cornerZ_one, ind_one]
  unfold add cmul hinge smul one; apply Prod.ext <;> simp only [] <;> grind

theorem edgeFactor_expand (z z' : Point Rat) (l r : Fin 3) :
    edgeFactor z' l r=add (edgeFactor z l r) (smul (ind r-ind l) (sub z' z)) := by
  unfold edgeFactor
  rw [cornerZ_expand z z' r, cornerZ_expand z z' l]
  unfold add sub smul; apply Prod.ext <;> simp only [] <;> grind

/-- **The field is glued across every hinge.** -/
theorem tfield_glued (hp : ∀ i, 0<i → parent i<i)
    (htree : TreeGlued F parent left right Lay) (hz : ∀ i, i<F → HasRatio (Lay i) (z i))
    (hw : ∀ i, 0<i → i<F → sq (wf parent left right z i)≠0) :
    FieldGlued F parent left right (tfield F parent left right Lay z η) := by
  intro i hi0 hi
  have hpi := hp i hi0
  have hA : vA F parent left right Lay z η i=
      add (pieceV (z (parent i)) (η (parent i)) (hingeVec Lay (parent i))
        (Sf F parent left right z η (parent i)) (left i)) (vA F parent left right Lay z η (parent i)) := by
    unfold vA; rw [anc_succ parent hp i hi0, List.map_cons, csum_cons]
  have hS : Sf F parent left right z η i=
      add (zetaF F parent left right z η i) (Sf F parent left right z η (parent i)) := by
    unfold Sf; rw [anc_succ parent hp i hi0, List.map_cons, csum_cons]
  have hrec := hinge_recurrence F parent left right Lay z htree hz i hi0 hi
  have hzeta : cmul (wf parent left right z i) (zetaF F parent left right z η i)=
      smul (czf left right i) (η (parent i)) := by
    unfold zetaF; rw [ite_eq_left (show 0<i ∧ i<F from ⟨hi0, hi⟩), ← cmul_assoc, cmul_cinv _ (hw i hi0 hi)]
    unfold cmul hinge one; apply Prod.ext <;> simp only [] <;> grind
  refine ⟨?_, ?_⟩
  · unfold tfield; rw [pieceV_zero, hA]
    unfold add; apply Prod.ext <;> simp only [] <;> grind
  · unfold tfield; rw [pieceV_one, hA, hS, hrec]
    have e : wf parent left right z i=edgeFactor (z (parent i)) (left i) (right i) := rfl
    rw [← e]
    revert hzeta
    unfold pieceV czf wf edgeFactor
    generalize zetaF F parent left right z η i=ζ
    generalize Sf F parent left right z η (parent i)=S
    generalize vA F parent left right Lay z η (parent i)=A
    generalize hingeVec Lay (parent i)=h
    intro hzeta
    simp only [add, sub, cmul, hinge, smul] at hzeta ⊢
    have h1 := congrArg Prod.fst hzeta; have h2 := congrArg Prod.snd hzeta
    simp only [] at h1 h2
    apply Prod.ext <;> simp only [] <;> grind

end Tree

/-! ### Error bounds -/

/-- One developed edge piece. -/
theorem piece_bound (zp z'p ηp σp hp h'p Sp ep : Point Rat) (l : Fin 3) (t Zc Hh SB Eh Hη Hσ : Rat)
    (ht : 0 ≤ t)
    (hz' : z'p=add (add zp (smul t ηp)) σp) (hh' : h'p=add (add hp (smul t (cmul hp Sp))) ep)
    (hZc : n1 (cornerZ zp l) ≤ Zc) (hHh : n1 hp ≤ Hh) (hSB : n1 Sp ≤ SB) (hEh : n1 ep ≤ Eh)
    (hη : n1 ηp ≤ Hη) (hσ : n1 σp ≤ Hσ) :
    n1 (sub (sub (cmul (cornerZ z'p l) h'p) (cmul (cornerZ zp l) hp)) (smul t (pieceV zp ηp hp Sp l))) ≤
      Zc*Eh+(t*Hη+Hσ)*(t*(Hh*SB)+Eh)+Hσ*Hh := by
  have e : sub (sub (cmul (cornerZ z'p l) h'p) (cmul (cornerZ zp l) hp)) (smul t (pieceV zp ηp hp Sp l))=
      add (add (cmul (cornerZ zp l) ep)
        (smul (ind l) (cmul (add (smul t ηp) σp) (add (smul t (cmul hp Sp)) ep))))
        (smul (ind l) (cmul σp hp)) := by
    rw [cornerZ_expand zp z'p l, hz', hh']
    unfold pieceV
    unfold add sub smul cmul hinge; apply Prod.ext <;> simp only [] <;> grind
  rw [e]
  have k1 := n1_add_le (add (cmul (cornerZ zp l) ep)
        (smul (ind l) (cmul (add (smul t ηp) σp) (add (smul t (cmul hp Sp)) ep)))) (smul (ind l) (cmul σp hp))
  have k2 := n1_add_le (cmul (cornerZ zp l) ep)
        (smul (ind l) (cmul (add (smul t ηp) σp) (add (smul t (cmul hp Sp)) ep)))
  have k3 := n1_cmul_le (cornerZ zp l) ep
  have k4 := n1_ind_le l (cmul (add (smul t ηp) σp) (add (smul t (cmul hp Sp)) ep))
  have k5 := n1_cmul_le (add (smul t ηp) σp) (add (smul t (cmul hp Sp)) ep)
  have k6 := n1_ind_le l (cmul σp hp)
  have k7 := n1_cmul_le σp hp
  -- factor bounds
  have hZc0 : 0 ≤ Zc := Rat.le_trans (n1_nonneg _) hZc
  have hEh0 : 0 ≤ Eh := Rat.le_trans (n1_nonneg _) hEh
  have hHh0 : 0 ≤ Hh := Rat.le_trans (n1_nonneg _) hHh
  have hSB0 : 0 ≤ SB := Rat.le_trans (n1_nonneg _) hSB
  have hη0 : 0 ≤ Hη := Rat.le_trans (n1_nonneg _) hη
  have hσ0 : 0 ≤ Hσ := Rat.le_trans (n1_nonneg _) hσ
  have f1 : n1 (add (smul t ηp) σp) ≤ t*Hη+Hσ := by
    have := n1_add_le (smul t ηp) σp
    have := n1_smul_le t ηp
    rw [Rat.abs_of_nonneg ht] at this
    have := Rat.mul_le_mul_of_nonneg_left hη ht
    grind
  have f2 : n1 (add (smul t (cmul hp Sp)) ep) ≤ t*(Hh*SB)+Eh := by
    have := n1_add_le (smul t (cmul hp Sp)) ep
    have := n1_smul_le t (cmul hp Sp)
    rw [Rat.abs_of_nonneg ht] at this
    have := n1_cmul_le hp Sp
    have m1 := Rat.mul_le_mul_of_nonneg_right hHh (n1_nonneg Sp)
    have m2 := Rat.mul_le_mul_of_nonneg_left hSB hHh0
    have := Rat.mul_le_mul_of_nonneg_left (show n1 (cmul hp Sp) ≤ Hh*SB by grind) ht
    grind
  have g1 : n1 (cornerZ zp l)*n1 ep ≤ Zc*Eh := by
    have := Rat.mul_le_mul_of_nonneg_right hZc (n1_nonneg ep)
    have := Rat.mul_le_mul_of_nonneg_left hEh hZc0
    grind
  have g2 : n1 (add (smul t ηp) σp)*n1 (add (smul t (cmul hp Sp)) ep) ≤ (t*Hη+Hσ)*(t*(Hh*SB)+Eh) := by
    have := Rat.mul_le_mul_of_nonneg_right f1 (n1_nonneg (add (smul t (cmul hp Sp)) ep))
    have := Rat.mul_le_mul_of_nonneg_left f2 (show 0 ≤ t*Hη+Hσ by have := Rat.mul_nonneg ht hη0; grind)
    grind
  have g3 : n1 σp*n1 hp ≤ Hσ*Hh := by
    have := Rat.mul_le_mul_of_nonneg_right hσ (n1_nonneg hp)
    have := Rat.mul_le_mul_of_nonneg_left hHh hσ0
    grind
  grind

/-! ### Ancestors -/

theorem anc_mem (parent : Nat → Nat) (hp : ∀ i, 0<i → parent i<i) :
    ∀ n i j, j ∈ anc parent n i → 0<j ∧ j ≤ i := by
  intro n
  induction n with
  | zero => intro i j h; simp [anc] at h
  | succ n ih =>
    intro i j h
    by_cases h0 : i=0
    · subst h0; simp [anc] at h
    · simp only [anc, h0, ite_false, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨by omega, Nat.le_refl _⟩
      · have := ih (parent i) j h; have := hp i (by omega); omega

theorem posSum_cons (parent : Nat → Nat) (left : Nat → Fin 3) (z : Nat → Point Rat) (q : Nat → Triangle Rat)
    (j : Nat) (js : List Nat) :
    posSum parent left z q (j :: js)=
      add (cmul (cornerZ (z (parent j)) (left j)) (hingeVec q (parent j))) (posSum parent left z q js) := rfl

/-- Sum of edge-piece errors along a list of faces. -/
theorem posSum_err (parent : Nat → Nat) (left : Nat → Fin 3) (z z' : Nat → Point Rat)
    (Lay X : Nat → Triangle Rat) (P : Nat → Point Rat) (t PB : Rat) :
    ∀ l : List Nat, (∀ j, j ∈ l →
      n1 (sub (sub (cmul (cornerZ (z' (parent j)) (left j)) (hingeVec X (parent j)))
        (cmul (cornerZ (z (parent j)) (left j)) (hingeVec Lay (parent j)))) (smul t (P j))) ≤ PB) →
    n1 (sub (sub (posSum parent left z' X l) (posSum parent left z Lay l)) (smul t (csum (l.map P)))) ≤
      (l.length : Rat)*PB
  | [], _ => by
    show n1 (sub (sub (0,0) (0,0)) (smul t (0,0))) ≤ ((0:Nat):Rat)*PB
    have e : sub (sub ((0:Rat),(0:Rat)) (0,0)) (smul t (0,0))=(0,0) := by
      unfold sub smul; apply Prod.ext <;> simp only [] <;> grind
    rw [e, n1_zero]; simp
  | j :: js, h => by
    rw [posSum_cons, posSum_cons, List.map_cons, csum_cons]
    have ih := posSum_err parent left z z' Lay X P t PB js (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have hj := h j List.mem_cons_self
    have e : sub (sub (add (cmul (cornerZ (z' (parent j)) (left j)) (hingeVec X (parent j)))
          (posSum parent left z' X js))
        (add (cmul (cornerZ (z (parent j)) (left j)) (hingeVec Lay (parent j))) (posSum parent left z Lay js)))
        (smul t (add (P j) (csum (js.map P))))=
      add (sub (sub (cmul (cornerZ (z' (parent j)) (left j)) (hingeVec X (parent j)))
        (cmul (cornerZ (z (parent j)) (left j)) (hingeVec Lay (parent j)))) (smul t (P j)))
        (sub (sub (posSum parent left z' X js) (posSum parent left z Lay js)) (smul t (csum (js.map P)))) := by
      unfold add sub smul; apply Prod.ext <;> simp only [] <;> grind
    rw [e]
    have k := n1_add_le (sub (sub (cmul (cornerZ (z' (parent j)) (left j)) (hingeVec X (parent j)))
        (cmul (cornerZ (z (parent j)) (left j)) (hingeVec Lay (parent j)))) (smul t (P j)))
        (sub (sub (posSum parent left z' X js) (posSum parent left z Lay js)) (smul t (csum (js.map P))))
    show _ ≤ ((js.length+1 : Nat) : Rat)*PB
    rw [Rat.natCast_add, Rat.add_mul]
    grind

/-! ### The corner expansion -/

section Main
variable (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
  (Lay X : Nat → Triangle Rat) (z z' η σ : Nat → Point Rat)

theorem cmul_zetaF (θ : Nat → Point Rat) (hw : ∀ i, 0<i → i<F → sq (wf parent left right z i)≠0)
    (i : Nat) (hi0 : 0<i) (hi : i<F) :
    cmul (wf parent left right z i) (zetaF F parent left right z θ i)=smul (czf left right i) (θ (parent i)) := by
  unfold zetaF; rw [ite_eq_left (show 0<i ∧ i<F from ⟨hi0, hi⟩), ← cmul_assoc, cmul_cinv _ (hw i hi0 hi)]
  unfold cmul hinge one; apply Prod.ext <;> simp only [] <;> grind

/-- Developed hinge error. -/
def hErr (t : Rat) (i : Nat) : Point Rat :=
  sub (sub (hingeVec X i) (hingeVec Lay i)) (smul t (cmul (hingeVec Lay i) (Sf F parent left right z η i)))

theorem hinge_err (hp : ∀ i, 0<i → parent i<i)
    (htL : TreeGlued F parent left right Lay) (htX : TreeGlued F parent left right X)
    (hzL : ∀ i, i<F → HasRatio (Lay i) (z i)) (hzX : ∀ i, i<F → HasRatio (X i) (z' i))
    (hroot : hingeVec X 0=hingeVec Lay 0) (hh0 : 0<n1 (hingeVec Lay 0))
    (t Z B : Rat) (D : Nat) (ht : 0 ≤ t)
    (hz' : ∀ i, i<F → z' i=add (add (z i) (smul t (η i))) (σ i))
    (hw : ∀ i, 0<i → i<F → sq (wf parent left right z i)≠0)
    (hZ : ∀ j, n1 (zetaF F parent left right z η j) ≤ Z) (hB : ∀ j, n1 (zetaF F parent left right z σ j) ≤ B)
    (i : Nat) (hi : i<F) (hD : (anc parent i i).length ≤ D) (hsmall : (D : Rat)*(t*Z+B) ≤ 1) :
    n1 (hErr F parent left right Lay X z η t i) ≤
      2*(n1 (hingeVec Lay i)*(((D : Rat)*(t*Z+B))*((D : Rat)*(t*Z+B))+(D : Rat)*B)) := by
  have hwexp : ∀ k, 0<k → k<F → wf parent left right z' k=
      cmul (wf parent left right z k) (add one (add (smul t (zetaF F parent left right z η k))
        (zetaF F parent left right z σ k))) := by
    intro k hk0 hk
    have hpk : parent k<F := by have := hp k hk0; omega
    have e1 := cmul_zetaF F parent left right z η hw k hk0 hk
    have e2 := cmul_zetaF F parent left right z σ hw k hk0 hk
    have ee : wf parent left right z' k=add (wf parent left right z k)
        (smul (czf left right k) (sub (z' (parent k)) (z (parent k)))) :=
      edgeFactor_expand _ _ _ _
    rw [ee, hz' (parent k) hpk]
    revert e1 e2
    generalize zetaF F parent left right z η k=a
    generalize zetaF F parent left right z σ k=b
    generalize wf parent left right z k=w
    intro e1 e2
    simp only [add, sub, smul, cmul, hinge, one] at e1 e2 ⊢
    have a1 := congrArg Prod.fst e1; have a2 := congrArg Prod.snd e1
    have b1 := congrArg Prod.fst e2; have b2 := congrArg Prod.snd e2
    simp only [] at a1 a2 b1 b2
    apply Prod.ext <;> simp only [] <;> grind
  have hT := hinge_taylor F parent hp (hingeVec Lay) (hingeVec X) (wf parent left right z)
    (wf parent left right z') (zetaF F parent left right z η) (zetaF F parent left right z σ) t Z B D ht
    (fun k hk0 hk => hinge_recurrence F parent left right Lay z htL hzL k hk0 hk)
    (fun k hk0 hk => hinge_recurrence F parent left right X z' htX hzX k hk0 hk)
    hwexp hZ hB i hi hD hsmall
  rw [hroot] at hT
  have e : sub (sub (cmul (hingeVec X i) (hingeVec Lay 0)) (cmul (hingeVec Lay i) (hingeVec Lay 0)))
      (smul t (cmul (cmul (hingeVec Lay i) (hingeVec Lay 0)) (csum ((anc parent i i).map (zetaF F parent left right z η)))))=
      cmul (hingeVec Lay 0) (hErr F parent left right Lay X z η t i) := by
    unfold hErr Sf
    generalize csum ((anc parent i i).map (zetaF F parent left right z η))=S
    unfold sub smul cmul hinge; apply Prod.ext <;> simp only [] <;> grind
  rw [e] at hT
  have k := n1_cmul_le (hingeVec Lay i) (hingeVec Lay 0)
  have hR0 : 0 ≤ ((D : Rat)*(t*Z+B))*((D : Rat)*(t*Z+B))+(D : Rat)*B := by
    have hB0 : 0 ≤ B := Rat.le_trans (n1_nonneg _) (hB 0)
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a:=D)) hB0
    have := square_nonnegative ((D : Rat)*(t*Z+B))
    grind
  have k2 := Rat.mul_le_mul_of_nonneg_right k hR0
  apply n1_cancel (hingeVec Lay 0) _ _ hh0
  have e2 : n1 (hingeVec Lay i)*n1 (hingeVec Lay 0)*(((D : Rat)*(t*Z+B))*((D : Rat)*(t*Z+B))+(D : Rat)*B)=
      n1 (hingeVec Lay 0)*(n1 (hingeVec Lay i)*(((D : Rat)*(t*Z+B))*((D : Rat)*(t*Z+B))+(D : Rat)*B)) := by grind
  grind

/-- The error bound of the corner expansion. -/
def cornerE (t Z B Hh Zc Hη Hσ : Rat) (D : Nat) : Rat :=
  ((D : Rat)+1)*(Zc*(2*(Hh*(((D : Rat)*(t*Z+B))*((D : Rat)*(t*Z+B))+(D : Rat)*B)))+
    (t*Hη+Hσ)*(t*(Hh*((D : Rat)*Z))+2*(Hh*(((D : Rat)*(t*Z+B))*((D : Rat)*(t*Z+B))+(D : Rat)*B)))+Hσ*Hh)

/-- **Lemmas T1 + T3 (shape-ratio form): the corner expansion of a normalised development.** -/
theorem corner_expansion (hp : ∀ i, 0<i → parent i<i)
    (htL : TreeGlued F parent left right Lay) (htX : TreeGlued F parent left right X)
    (hzL : ∀ i, i<F → HasRatio (Lay i) (z i)) (hzX : ∀ i, i<F → HasRatio (X i) (z' i))
    (hroot_a : (X 0).a=(Lay 0).a) (hroot : hingeVec X 0=hingeVec Lay 0) (hh0 : 0<n1 (hingeVec Lay 0))
    (t Z B Hh Zc Hη Hσ : Rat) (D : Nat) (ht : 0 ≤ t)
    (hz' : ∀ i, i<F → z' i=add (add (z i) (smul t (η i))) (σ i))
    (hw : ∀ i, 0<i → i<F → sq (wf parent left right z i)≠0)
    (hZ : ∀ j, n1 (zetaF F parent left right z η j) ≤ Z) (hB : ∀ j, n1 (zetaF F parent left right z σ j) ≤ B)
    (hD : ∀ i, i<F → (anc parent i i).length ≤ D) (hsmall : (D : Rat)*(t*Z+B) ≤ 1)
    (hHh : ∀ i, i<F → n1 (hingeVec Lay i) ≤ Hh) (hZc : ∀ i, i<F → ∀ k, n1 (cornerZ (z i) k) ≤ Zc)
    (hη : ∀ i, i<F → n1 (η i) ≤ Hη) (hσ : ∀ i, i<F → n1 (σ i) ≤ Hσ) :
    ∀ i, i<F → CornerExp X Lay (tfield F parent left right Lay z η) t (cornerE t Z B Hh Zc Hη Hσ D) i := by
  have hZ0 : 0 ≤ Z := Rat.le_trans (n1_nonneg _) (hZ 0)
  have hB0 : 0 ≤ B := Rat.le_trans (n1_nonneg _) (hB 0)
  -- the piece bound at every face
  have hpiece : ∀ p, p<F → ∀ l : Fin 3,
      n1 (sub (sub (cmul (cornerZ (z' p) l) (hingeVec X p)) (cmul (cornerZ (z p) l) (hingeVec Lay p)))
        (smul t (pieceV (z p) (η p) (hingeVec Lay p) (Sf F parent left right z η p) l))) ≤
      Zc*(2*(Hh*(((D : Rat)*(t*Z+B))*((D : Rat)*(t*Z+B))+(D : Rat)*B)))+
        (t*Hη+Hσ)*(t*(Hh*((D : Rat)*Z))+2*(Hh*(((D : Rat)*(t*Z+B))*((D : Rat)*(t*Z+B))+(D : Rat)*B)))+Hσ*Hh := by
    intro p hpF l
    have hE := hinge_err F parent left right Lay X z z' η σ hp htL htX hzL hzX hroot hh0 t Z B D ht hz' hw hZ hB
      p hpF (hD p hpF) hsmall
    have hR0 : 0 ≤ ((D : Rat)*(t*Z+B))*((D : Rat)*(t*Z+B))+(D : Rat)*B := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a:=D)) hB0
      have := square_nonnegative ((D : Rat)*(t*Z+B))
      grind
    have hE' : n1 (hErr F parent left right Lay X z η t p) ≤
        2*(Hh*(((D : Rat)*(t*Z+B))*((D : Rat)*(t*Z+B))+(D : Rat)*B)) := by
      have := Rat.mul_le_mul_of_nonneg_right (hHh p hpF) hR0
      grind
    have hSB : n1 (Sf F parent left right z η p) ≤ (D : Rat)*Z := by
      unfold Sf
      have := n1_csum_le ((anc parent p p).map (zetaF F parent left right z η))
      have := nsum_map_le (zetaF F parent left right z η) Z hZ (anc parent p p)
      have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (hD p hpF)) hZ0
      grind
    apply piece_bound (z p) (z' p) (η p) (σ p) (hingeVec Lay p) (hingeVec X p)
      (Sf F parent left right z η p) (hErr F parent left right Lay X z η t p) l t Zc Hh ((D : Rat)*Z)
      _ Hη Hσ ht (hz' p hpF) _ (hZc p hpF l) (hHh p hpF) hSB hE' (hη p hpF) (hσ p hpF)
    unfold hErr; unfold add sub smul; apply Prod.ext <;> simp only [] <;> grind
  intro i hi k
  have hPB0 : 0 ≤ Zc*(2*(Hh*(((D : Rat)*(t*Z+B))*((D : Rat)*(t*Z+B))+(D : Rat)*B)))+
        (t*Hη+Hσ)*(t*(Hh*((D : Rat)*Z))+2*(Hh*(((D : Rat)*(t*Z+B))*((D : Rat)*(t*Z+B))+(D : Rat)*B)))+Hσ*Hh :=
    Rat.le_trans (n1_nonneg _) (hpiece 0 (by omega) 0)
  -- the first corners
  have hsum := posSum_err parent left z z' Lay X
    (fun j => pieceV (z (parent j)) (η (parent j)) (hingeVec Lay (parent j)) (Sf F parent left right z η (parent j)) (left j))
    t _ (anc parent i i) (by
      intro j hj
      have hm := anc_mem parent hp i i j hj
      have := hp j hm.1
      exact hpiece (parent j) (by omega) (left j))
  have cX := corner_position F parent left right hp X z' htX hzX i hi
  have cL := corner_position F parent left right hp Lay z htL hzL i hi
  have kX := corner_ratio (X i) (z' i) (hzX i hi) k
  have kL := corner_ratio (Lay i) (z i) (hzL i hi) k
  have hk := hpiece i hi k
  have e : sub (sub (corner (X i) k) (corner (Lay i) k)) (smul t (tfield F parent left right Lay z η i k))=
      add (sub (sub (posSum parent left z' X (anc parent i i)) (posSum parent left z Lay (anc parent i i)))
          (smul t (csum ((anc parent i i).map fun j => pieceV (z (parent j)) (η (parent j))
            (hingeVec Lay (parent j)) (Sf F parent left right z η (parent j)) (left j)))))
        (sub (sub (cmul (cornerZ (z' i) k) (hingeVec X i)) (cmul (cornerZ (z i) k) (hingeVec Lay i)))
          (smul t (pieceV (z i) (η i) (hingeVec Lay i) (Sf F parent left right z η i) k))) := by
    rw [kX, kL]
    change sub (sub (add (X i).a (cmul (cornerZ (z' i) k) (hingeVec X i)))
      (add (Lay i).a (cmul (cornerZ (z i) k) (hingeVec Lay i)))) _=_
    generalize hingeVec X i=hX
    rw [cX, cL, hroot_a]
    unfold tfield vA
    generalize posSum parent left z' X (anc parent i i)=PX
    generalize posSum parent left z Lay (anc parent i i)=PL
    unfold add sub smul; apply Prod.ext <;> simp only [] <;> grind
  rw [e]
  have k1 := n1_add_le (sub (sub (posSum parent left z' X (anc parent i i)) (posSum parent left z Lay (anc parent i i)))
          (smul t (csum ((anc parent i i).map fun j => pieceV (z (parent j)) (η (parent j))
            (hingeVec Lay (parent j)) (Sf F parent left right z η (parent j)) (left j)))))
        (sub (sub (cmul (cornerZ (z' i) k) (hingeVec X i)) (cmul (cornerZ (z i) k) (hingeVec Lay i)))
          (smul t (pieceV (z i) (η i) (hingeVec Lay i) (Sf F parent left right z η i) k)))
  have k2 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (hD i hi)) hPB0
  unfold cornerE
  rw [Rat.add_mul, Rat.one_mul]
  grind

end Main

end ConvexUnfolding.SectionI.TheoremT
