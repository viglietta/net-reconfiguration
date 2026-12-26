module

public import ConvexUnfolding.Nets.TheoremT.Numeric
public import ConvexUnfolding.Nets.TheoremT.FaceRatio

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Theorem T: Corollary T in the form used by FIB (`H2Witness.CorT`), from tree-level data

Module `ConvexUnfolding.Nets.TheoremT.ConBody`, namespace `ConvexUnfolding.SectionI.TheoremT`.

`CorTF F X Lay V Adm C Γ` is FIB's `H2W.CorT X Lay V Adm C Γ` with the faces restricted to `f, g < F` (Theorem T
is a statement about the faces of the tree; FIB's `cut_witness` only uses two faces `L, Rt < F`).

Proved:

* `czf_abs`, `zetaF_bound`: `n1 (zetaF … θ j) ≤ Wi·Θ` from `n1 (cinv (wf j)) ≤ Wi`, `n1 (θ i) ≤ Θ`;
* `n1_csum_mem`, `pieceV_bound`, **`tfield_bound`**: `n1 (tfield i k) ≤ (D+1)(Zc·Hh·D·Z + Hη·Hh)`;
* `sigma_split`: `z' = z + t η + (z' − z − t η)` (the remainder `σ` of W3's G3 is `z' − z − t η`);
* **`corTF_of_expansion`**: Corollary T for a glued development `Bod` of a tree with flat layout `Lay`, for
  every first-order field `U` of the tree (FHT §4.1), with the thresholds
  `C = t·(8·Bw²·R·Vb) + remT` and any `Γ` with `remT ≤ Γ·t`, under the hypotheses of `theoremT_FHT`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SectionI.PropW

/-- FIB's `CorT`, restricted to the faces of the tree. -/
def CorTF (F : Nat) (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (Adm : Rat × Rat × Rat → Prop) (C Γ : Rat) : Prop :=
  (∀ f g wa wb wc, f<F → g<F → Adm wa → Adm wb → Adm wc → C<Dval Lay f g wa wb wc → 0<Dval X f g wa wb wc) ∧
  (∀ f g wa wb wc, f<F → g<F → Adm wa → Adm wb → Adm wc → Dval Lay f g wa wb wc=0 →
    Γ<D1val Lay V f g wa wb wc → 0<Dval X f g wa wb wc)

/-- Admissible barycentric weights. -/
def AdmW (Bw : Rat) (w : Rat × Rat × Rat) : Prop := Bary w ∧ bmass w ≤ Bw

theorem czf_abs (left right : Nat → Fin 3) (i : Nat) : (czf left right i).abs ≤ 1 := by
  apply abs_le_of <;> unfold czf ind <;> split <;> split <;> grind

theorem zetaF_bound (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3) (z θ : Nat → Point Rat)
    (Wi Θ : Rat) (hp : ∀ i, 0<i → parent i<i) (hW0 : 0 ≤ Wi) (hT0 : 0 ≤ Θ)
    (hWi : ∀ j, 0<j → j<F → n1 (TheoremT.cinv (wf parent left right z j)) ≤ Wi)
    (hθ : ∀ i, i<F → n1 (θ i) ≤ Θ) : ∀ j, n1 (zetaF F parent left right z θ j) ≤ Wi*Θ := by
  intro j
  unfold zetaF
  split
  · rename_i h
    have hpj : parent j<F := by have := hp j h.1; omega
    have k1 := n1_cmul_le (TheoremT.cinv (wf parent left right z j)) (smul (czf left right j) (θ (parent j)))
    have k2 := n1_smul_le (czf left right j) (θ (parent j))
    have k3 := Rat.mul_le_mul_of_nonneg_right (czf_abs left right j) (n1_nonneg (θ (parent j)))
    have k4 : n1 (smul (czf left right j) (θ (parent j))) ≤ Θ := by have := hθ _ hpj; grind
    have := mul_le_mul4 _ _ _ _ (n1_nonneg _) (n1_nonneg _) (hWi j h.1 h.2) k4
    grind
  · rw [n1_zero]; exact Rat.mul_nonneg hW0 hT0

theorem n1_csum_mem (f : Nat → Point Rat) (Bd : Rat) :
    ∀ l : List Nat, (∀ j, j ∈ l → n1 (f j) ≤ Bd) → n1 (csum (l.map f)) ≤ (l.length : Rat)*Bd
  | [], _ => by show n1 (0,0) ≤ ((0:Nat):Rat)*Bd; rw [n1_zero]; simp
  | j :: l, h => by
    rw [List.map_cons, csum_cons]
    have ih := n1_csum_mem f Bd l (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have := n1_add_le (f j) (csum (l.map f))
    have := h j List.mem_cons_self
    show _ ≤ ((l.length+1 : Nat) : Rat)*Bd
    rw [Rat.natCast_add, Rat.add_mul]; grind

theorem pieceV_bound (zp ηp hp Sp : Point Rat) (l : Fin 3) (Zc Hh SB Hη : Rat)
    (hZc : n1 (cornerZ zp l) ≤ Zc) (hHh : n1 hp ≤ Hh) (hSB : n1 Sp ≤ SB) (hη : n1 ηp ≤ Hη) :
    n1 (pieceV zp ηp hp Sp l) ≤ Zc*(Hh*SB)+Hη*Hh := by
  unfold pieceV
  have k1 := n1_add_le (cmul (cornerZ zp l) (cmul hp Sp)) (smul (ind l) (cmul ηp hp))
  have k2 := n1_cmul_le (cornerZ zp l) (cmul hp Sp)
  have k3 := n1_cmul_le hp Sp
  have k4 := n1_ind_le l (cmul ηp hp)
  have k5 := n1_cmul_le ηp hp
  have hHh0 : 0 ≤ Hh := Rat.le_trans (n1_nonneg _) hHh
  have m1 := mul_le_mul4 _ _ _ _ (n1_nonneg _) (n1_nonneg _) hHh hSB
  have m2 := mul_le_mul4 _ _ _ _ (n1_nonneg _) (Rat.mul_nonneg (n1_nonneg hp) (n1_nonneg Sp)) hZc m1
  have m3 := mul_le_mul4 _ _ _ _ (n1_nonneg _) (n1_nonneg _) hη hHh
  have m4 := Rat.mul_le_mul_of_nonneg_left k3 (n1_nonneg (cornerZ zp l))
  grind

/-- **Bound on the explicit field.** -/
theorem tfield_bound (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (Lay : Nat → Triangle Rat) (z η : Nat → Point Rat) (hp : ∀ i, 0<i → parent i<i)
    (Z Hh Zc Hη : Rat) (D : Nat)
    (hZ : ∀ j, n1 (zetaF F parent left right z η j) ≤ Z) (hD : ∀ i, i<F → (anc parent i i).length ≤ D)
    (hHh : ∀ i, i<F → n1 (hingeVec Lay i) ≤ Hh) (hZc : ∀ i, i<F → ∀ k, n1 (cornerZ (z i) k) ≤ Zc)
    (hη : ∀ i, i<F → n1 (η i) ≤ Hη) :
    ∀ i, i<F → ∀ k, n1 (tfield F parent left right Lay z η i k) ≤ ((D : Rat)+1)*(Zc*(Hh*((D : Rat)*Z))+Hη*Hh) := by
  have hZ0 : 0 ≤ Z := Rat.le_trans (n1_nonneg _) (hZ 0)
  have hS : ∀ p, p<F → n1 (Sf F parent left right z η p) ≤ (D : Rat)*Z := by
    intro p hpF
    unfold Sf
    have := n1_csum_le ((anc parent p p).map (zetaF F parent left right z η))
    have := nsum_map_le (zetaF F parent left right z η) Z hZ (anc parent p p)
    have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (hD p hpF)) hZ0
    grind
  have hpc : ∀ p, p<F → ∀ l, n1 (pieceV (z p) (η p) (hingeVec Lay p) (Sf F parent left right z η p) l) ≤
      Zc*(Hh*((D : Rat)*Z))+Hη*Hh :=
    fun p hpF l => pieceV_bound _ _ _ _ l Zc Hh _ Hη (hZc p hpF l) (hHh p hpF) (hS p hpF) (hη p hpF)
  intro i hi k
  have hPV0 : 0 ≤ Zc*(Hh*((D : Rat)*Z))+Hη*Hh := Rat.le_trans (n1_nonneg _) (hpc i hi k)
  unfold tfield vA
  have hsum := n1_csum_mem (fun j => pieceV (z (parent j)) (η (parent j)) (hingeVec Lay (parent j))
    (Sf F parent left right z η (parent j)) (left j)) _ (anc parent i i) (by
      intro j hj
      have hm := anc_mem parent hp i i j hj
      have := hp j hm.1
      exact hpc (parent j) (by omega) (left j))
  have kk := n1_add_le (csum ((anc parent i i).map fun j => pieceV (z (parent j)) (η (parent j))
    (hingeVec Lay (parent j)) (Sf F parent left right z η (parent j)) (left j)))
    (pieceV (z i) (η i) (hingeVec Lay i) (Sf F parent left right z η i) k)
  have k2 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (hD i hi)) hPV0
  have k3 := hpc i hi k
  rw [Rat.add_mul, Rat.one_mul]
  grind

theorem sigma_split (z z' η : Point Rat) (t : Rat) :
    z'=add (add z (smul t η)) (sub (sub z' z) (smul t η)) := by
  unfold add sub smul; apply Prod.ext <;> simp only [] <;> grind

/-- **Corollary T (FIB's form) for a glued development of a tree, from the per-face expansion.** -/
theorem corTF_of_expansion (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (Lay Bod : Nat → Triangle Rat) (z z' η σ : Nat → Point Rat) (c0 : Point Rat)
    (hp : ∀ i, 0<i → parent i<i)
    (htL : TreeGlued F parent left right Lay) (htB : TreeGlued F parent left right Bod)
    (hzL : ∀ i, i<F → HasRatio (Lay i) (z i)) (hzB : ∀ i, i<F → HasRatio (Bod i) (z' i))
    (hnd : ∀ i, i<F → Nondegenerate (Lay i))
    (hc0 : cmul c0 (hingeVec Bod 0)=hingeVec Lay 0) (hc0pos : 0<sq c0) (hh0 : 0<n1 (hingeVec Lay 0))
    (Hgt : Nat → Fin 3 → Rat)
    (hHg : ∀ i, 0<i → i<F → Hgt i 0=Hgt (parent i) (left i) ∧ Hgt i 1=Hgt (parent i) (right i))
    (hR : ∀ i, i<F → RatioEqs (z i) (η i) (hingeVec Lay i) (Hgt i 0) (Hgt i 1) (Hgt i 2))
    (U : Nat → Fin 3 → Point Rat) (hU : FirstOrderField F parent left right Lay Hgt U)
    (t Z B Hh Zc Hη Hσ : Rat) (D : Nat) (ht : 0<t)
    (hz' : ∀ i, i<F → z' i=add (add (z i) (smul t (η i))) (σ i))
    (hw : ∀ i, 0<i → i<F → sq (wf parent left right z i)≠0)
    (hZ : ∀ j, n1 (zetaF F parent left right z η j) ≤ Z) (hB : ∀ j, n1 (zetaF F parent left right z σ j) ≤ B)
    (hD : ∀ i, i<F → (anc parent i i).length ≤ D) (hsmall : (D : Rat)*(t*Z+B) ≤ 1)
    (hHh : ∀ i, i<F → n1 (hingeVec Lay i) ≤ Hh) (hZc : ∀ i, i<F → ∀ k, n1 (cornerZ (z i) k) ≤ Zc)
    (hη : ∀ i, i<F → n1 (η i) ≤ Hη) (hσ : ∀ i, i<F → n1 (σ i) ≤ Hσ)
    (Bw Rr Vb : Rat) (hRr : 0 ≤ Rr) (hVb0 : 0 ≤ Vb)
    (hRad : ∀ i, i<F → n1 (Lay i).a ≤ Rr ∧ n1 (Lay i).b ≤ Rr ∧ n1 (Lay i).c ≤ Rr)
    (hVb : ∀ i, i<F → ∀ k, n1 (tfield F parent left right Lay z η i k) ≤ Vb)
    (Γ : Rat)
    (hΓ : remT t (cornerE t Z B Hh Zc Hη Hσ D) Bw (2*Bw*Rr) (2*Bw*Vb) (2*Bw*Rr) (2*Bw*Vb) ≤ Γ*t) :
    CorTF F Bod Lay U (AdmW Bw)
      (t*((2*Bw*Vb)*(2*Bw*Rr)+(2*Bw*Rr)*(2*Bw*Vb))+
        remT t (cornerE t Z B Hh Zc Hη Hσ D) Bw (2*Bw*Rr) (2*Bw*Vb) (2*Bw*Rr) (2*Bw*Vb)) Γ := by
  have ht0 : 0 ≤ t := Rat.le_of_lt ht
  have hX := corner_expansion F parent left right Lay (normalDev c0 Bod Lay) z z' η σ hp htL
    (normal_tree F parent left right c0 Bod Lay htB) hzL
    (fun i hi => normal_ratio c0 Bod Lay i (z' i) (hzB i hi))
    (normal_root_a c0 Bod Lay) (normal_root_h c0 Bod Lay hc0) hh0 t Z B Hh Zc Hη Hσ D ht0 hz' hw
    hZ hB hD hsmall hHh hZc hη hσ
  have hVt : ∀ i, i<F → n1 (cornerTri (tfield F parent left right Lay z η) i).a ≤ Vb ∧
      n1 (cornerTri (tfield F parent left right Lay z η) i).b ≤ Vb ∧
      n1 (cornerTri (tfield F parent left right Lay z η) i).c ≤ Vb :=
    fun i hi => ⟨hVb i hi 0, hVb i hi 1, hVb i hi 2⟩
  refine ⟨?_, ?_⟩
  · intro f g wa wb wc hf hg ⟨ha, hma⟩ ⟨hb, hmb⟩ ⟨hc, hmc⟩ hC
    have hE : 0 ≤ cornerE t Z B Hh Zc Hη Hσ D := Rat.le_trans (n1_nonneg _) (hX f hf 0)
    have h0 := transfer_T0 (normalDev c0 Bod Lay) Lay (tfield F parent left right Lay z η) t
      (cornerE t Z B Hh Zc Hη Hσ D) Bw (2*Bw*Rr) (2*Bw*Vb) (2*Bw*Rr) (2*Bw*Vb) f g wa wb wc ht0
      (hX f hf) (hX g hg) hma hmb hmc hE
      (radius_bounds _ _ wb wa Rr Bw (hRad f hf) (hRad f hf) hmb hma hRr)
      (radius_bounds _ _ wb wa Vb Bw (hVt f hf) (hVt f hf) hmb hma hVb0)
      (radius_bounds _ _ wc wa Rr Bw (hRad g hg) (hRad f hf) hmc hma hRr)
      (radius_bounds _ _ wc wa Vb Bw (hVt g hg) (hVt f hf) hmc hma hVb0)
    have hab := abs_nonneg' (Dval (normalDev c0 Bod Lay) f g wa wb wc-Dval Lay f g wa wb wc)
    have hle := le_abs (Dval Lay f g wa wb wc)
    unfold remT at hC
    have hci := corollaryT_i c0 Bod Lay f g wa wb wc ha hb hc hc0pos _ h0 (by grind)
    exact hci.1 (by grind)
  · intro f g wa wb wc hf hg ⟨ha, hma⟩ ⟨hb, hmb⟩ ⟨hc, hmc⟩ hD0 hrow
    have hT := theoremT_FHT F parent left right Lay Bod z z' η σ c0 hp htL htB hzL hzB hnd hc0 hh0 Hgt hHg hR U hU
      t Z B Hh Zc Hη Hσ D ht0 hz' hw hZ hB hD hsmall hHh hZc hη hσ f g hf hg wa wb wc ha hb hc
      Bw (2*Bw*Rr) (2*Bw*Vb) (2*Bw*Rr) (2*Bw*Vb) hma hmb hmc
      (radius_bounds _ _ wb wa Rr Bw (hRad f hf) (hRad f hf) hmb hma hRr)
      (radius_bounds _ _ wb wa Vb Bw (hVt f hf) (hVt f hf) hmb hma hVb0)
      (radius_bounds _ _ wc wa Rr Bw (hRad g hg) (hRad f hf) hmc hma hRr)
      (radius_bounds _ _ wc wa Vb Bw (hVt g hg) (hVt f hf) hmc hma hVb0)
    have hrem0 := Rat.le_trans (abs_nonneg' _) hT
    have hΓ0 : 0 ≤ Γ := by
      by_cases h : 0 ≤ Γ
      · exact h
      · exfalso
        have := Rat.mul_lt_mul_of_pos_right (show Γ<0 by grind) ht
        grind
    have hle := le_abs (D1val Lay U f g wa wb wc)
    have hc2 := corollaryT_ii c0 Bod Lay f g wa wb wc ha hb hc hc0pos t (kappaRoot Lay Hgt)
      (D1val Lay U f g wa wb wc) _ Γ ht hD0 hT hΓ (by grind)
    exact hc2.1 (by grind)

end ConvexUnfolding.SectionI.TheoremT
