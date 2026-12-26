module

public import ConvexUnfolding.Nets.TheoremT.FirstOrder
public import ConvexUnfolding.Nets.Fibers.H2Witness

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# FHT Lemma H2.1 (cut holonomy) in TT's vocabulary, by a face-local argument

**Setting (abstract, parametric in the cut relation).** Vertices are natural numbers with layout
positions `pos v`. `u F v` is the value at the vertex `v` of the first-order field of the face `F`
(corner-value form; TT's `V F k = u F (vertex k of F)`). `lf a b` is the face to the left of the
directed edge `a → b`. For every vertex `z` of a set `S` (a duplicate-free list), `nb z` is the
counterclockwise list of its neighbours, and the star is closed: `lf w' z = lf z w` for consecutive
`w, w'` (`Cyclic`). The cut relation enters only through two hypotheses: every edge from `S` to the
outside other than `x → y` is a hinge (the two faces' fields agree at both ends), and edges inside
`S` carry the same normal strain in both faces (`e·ΔU_A = e·ΔU_B`; this is what `FieldStrain` with
vertex heights gives, `compat_of_strain`).

**The argument (P4's repaired cycle argument made face-local).** For a face `F` and an edge `zw`,
`σ_F(z,w)` is the infinitesimal rigid motion with value `U_F(z)` at `z` and the rotation rate
`ω_F(z,w) = det(e, ΔU_F)/|e|²` of `U_F` along `e = p_w − p_z`. Then
`φ(z,w) = σ_{lf w z}(z,w) − σ_{lf z w}(z,w)` vanishes on hinges (`hinge_zero`), is antisymmetric
inside `S` (`pair_antisymm`, from equal normal strain), and around a closed star sums to
`−κ_z J(p − p_z)` with `κ_z = Σ_w (ω_{lf z w}(z,w) − ω_{lf w z}(z,w))` (`star_sum`). Summing over
`S`, everything cancels except `φ(x,y)` (`cut_sum`), and on the line `xy`, `φ(x,y)` is
`U_Rt − U_L` up to a multiple of `e` (`phi_cut`). No cycle structure of the crossings is needed
(this replaces steps 2–3 of P4 the design notes §5, whose in-degree = out-degree property is the
face-local cancellation used here). Everything is stated after taking `det(e₀, ·)` with an
arbitrary vector `e₀`, which determines the vector identity.

Proved (hypotheses as displayed):
* `cut_holonomy`: `det(e₀, φ(x,y)(p)) = −Σ_{z∈S} κ_z e₀·(p − p_z)` for every `e₀`, `p`;
* `h21_cut`: with `e = p_y − p_x` and `p = (1−λ)p_x + λp_y`:
  `det(e, U_Rt(p) − U_L(p)) = −q(p)`, `q(p) = Σ_{z∈S} κ_z e·(p − p_z)` (**FHT Lemma H2.1**);
* `d1_cut_L`, `d1_cut_R`: TT's `D1val Lay V L Rt e0 e1 (λ,1−λ,0)` and
  `D1val Lay V Rt L e0 e1 (1−λ,λ,0)` both equal `det(e, U_Rt(p) − U_L(p))` (so `= −q(p)`: the
  inputs `hcutL`, `hcutR` of `H2W.cut_witness`);
* `kap_gradient`: if on each face at `z` the field is `M_F + (rigid)` with `M_F e = (g_F·e/2) g_F`
  and adjacent gradients agree along the common edge, `κ_z = Σ_w ½ det(g_{lf w z}, g_{lf z w})`,
  i.e. FHT's first-order curvature `½ Σ det(g_{f_i}, g_{f_{i+1}})`;
* `compat_of_strain`: TT's edgewise strain with vertex heights gives the equal-normal-strain
  hypothesis.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.Hol

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.PropW

/-! ## 1. Finite sums over lists of vertices -/

/-- `Σ_{w ∈ l} f w`. -/
def lsum : List Nat → (Nat → Rat) → Rat
  | [], _ => 0
  | a :: l, f => f a + lsum l f

theorem lsum_cons (a : Nat) (l : List Nat) (f : Nat → Rat) : lsum (a :: l) f = f a + lsum l f := rfl

theorem lsum_append (l m : List Nat) (f : Nat → Rat) : lsum (l ++ m) f = lsum l f + lsum m f := by
  induction l with
  | nil => show lsum m f = 0 + lsum m f; rw [Rat.zero_add]
  | cons a l ih => rw [List.cons_append, lsum_cons, lsum_cons, ih, Rat.add_assoc]

theorem lsum_congr (l : List Nat) (f g : Nat → Rat) (h : ∀ w ∈ l, f w = g w) : lsum l f = lsum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [lsum_cons, lsum_cons, h a (List.mem_cons_self), ih (fun w hw => h w (List.mem_cons_of_mem a hw))]

theorem lsum_add (l : List Nat) (f g : Nat → Rat) : lsum l (fun w => f w + g w) = lsum l f + lsum l g := by
  induction l with
  | nil => show (0 : Rat) = 0 + 0; rw [Rat.add_zero]
  | cons a l ih => rw [lsum_cons, lsum_cons, lsum_cons, ih]; grind

theorem lsum_sub (l : List Nat) (f g : Nat → Rat) : lsum l (fun w => f w - g w) = lsum l f - lsum l g := by
  induction l with
  | nil => show (0 : Rat) = 0 - 0; grind
  | cons a l ih => rw [lsum_cons, lsum_cons, lsum_cons, ih]; grind

theorem lsum_mul (l : List Nat) (f : Nat → Rat) (c : Rat) : lsum l (fun w => f w * c) = lsum l f * c := by
  induction l with
  | nil => show (0 : Rat) = 0 * c; rw [Rat.zero_mul]
  | cons a l ih => rw [lsum_cons, lsum_cons, ih]; grind

theorem lsum_zero (l : List Nat) : lsum l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [lsum_cons, ih, Rat.add_zero]

theorem lsum_neg (l : List Nat) (f : Nat → Rat) : lsum l (fun w => -f w) = -lsum l f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [lsum_cons, lsum_cons, ih]; grind

theorem lsum_ite_eq (l : List Nat) (hl : l.Nodup) (a : Nat) (c : Rat) :
    lsum l (fun w => if w = a then c else 0) = if a ∈ l then c else 0 := by
  induction l with
  | nil => simp [lsum]
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    rw [lsum_cons, ih hl.2]
    by_cases hb : b = a
    · subst hb; simp [hl.1, Rat.add_zero]
    · have : (a ∈ b :: l) ↔ a ∈ l := by
        constructor
        · intro h; rcases List.mem_cons.mp h with h | h
          · exact absurd h.symm hb
          · exact h
        · exact List.mem_cons_of_mem b
      simp only [hb, ite_false, this]; grind

/-- Exchange of a double sum. -/
theorem lsum_comm (l m : List Nat) (f : Nat → Nat → Rat) :
    lsum l (fun z => lsum m (fun w => f z w)) = lsum m (fun w => lsum l (fun z => f z w)) := by
  induction l with
  | nil => exact (lsum_zero m).symm
  | cons a l ih =>
    rw [lsum_cons, ih]
    have := lsum_add m (fun w => f a w) (fun w => lsum l (fun z => f z w))
    rw [← this]; rfl

/-- Summing `f` over `l ∩ m` in two ways (both lists duplicate-free). -/
theorem lsum_filter_swap (l m : List Nat) (hl : l.Nodup) (hm : m.Nodup) (f : Nat → Rat) :
    lsum l (fun w => if w ∈ m then f w else 0) = lsum m (fun w => if w ∈ l then f w else 0) := by
  induction l with
  | nil =>
    rw [lsum_congr m _ (fun _ => 0) (fun w _ => by simp)]
    rw [lsum_zero]; rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [lsum_cons, ih hl.2]
    have hsplit : ∀ w ∈ m, (if w ∈ a :: l then f w else 0) =
        (if w = a then f a else 0) + (if w ∈ l then f w else 0) := by
      intro w _
      by_cases hw : w = a
      · subst hw; simp [hl.1, Rat.add_zero]
      · have : (w ∈ a :: l) ↔ w ∈ l := by
          constructor
          · intro h; rcases List.mem_cons.mp h with h | h
            · exact absurd h hw
            · exact h
          · exact List.mem_cons_of_mem a
        simp only [this, hw, ite_false]; grind
    rw [lsum_congr m _ _ hsplit, lsum_add, lsum_ite_eq m hm a (f a)]

/-- An antisymmetric double sum vanishes. -/
theorem lsum_antisymm (l : List Nat) (ψ : Nat → Nat → Rat)
    (h : ∀ z ∈ l, ∀ w ∈ l, ψ z w = -ψ w z) : lsum l (fun z => lsum l (fun w => ψ z w)) = 0 := by
  have h1 := lsum_comm l l ψ
  have h2 : lsum l (fun w => lsum l (fun z => ψ z w)) = lsum l (fun w => -lsum l (fun z => ψ w z)) := by
    apply lsum_congr; intro w hw
    rw [← lsum_neg]; apply lsum_congr; intro z hz; exact h z hz w hw
  rw [h2, lsum_neg] at h1
  grind

/-! ## 2. Pairs, zips and the rotated neighbour list -/

/-- `Σ_{q ∈ l} f q` over pairs. -/
def psum : List (Nat × Nat) → (Nat × Nat → Rat) → Rat
  | [], _ => 0
  | q :: l, f => f q + psum l f

theorem psum_congr (l : List (Nat × Nat)) (f g : Nat × Nat → Rat) (h : ∀ q ∈ l, f q = g q) :
    psum l f = psum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show f a + psum l f = g a + psum l g
    rw [h a (List.mem_cons_self), ih (fun q hq => h q (List.mem_cons_of_mem a hq))]

theorem psum_zip_fst (l l' : List Nat) (hlen : l.length = l'.length) (f : Nat → Rat) :
    psum (List.zip l l') (fun q => f q.1) = lsum l f := by
  induction l generalizing l' with
  | nil => rfl
  | cons a l ih =>
    cases l' with
    | nil => simp at hlen
    | cons b l' =>
      show f a + psum (List.zip l l') (fun q => f q.1) = f a + lsum l f
      rw [ih l' (by simpa using hlen)]

theorem psum_zip_snd (l l' : List Nat) (hlen : l.length = l'.length) (f : Nat → Rat) :
    psum (List.zip l l') (fun q => f q.2) = lsum l' f := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons b l' => simp at hlen
  | cons a l ih =>
    cases l' with
    | nil => simp at hlen
    | cons b l' =>
      show f b + psum (List.zip l l') (fun q => f q.2) = f b + lsum l' f
      rw [ih l' (by simpa using hlen)]

/-- The neighbour list rotated by one: the successor of `l[i]` is `(rot1 l)[i]`. -/
def rot1 : List Nat → List Nat
  | [] => []
  | a :: l => l ++ [a]

theorem rot1_length (l : List Nat) : (rot1 l).length = l.length := by
  cases l with
  | nil => rfl
  | cons a l => simp [rot1]

theorem lsum_rot1 (l : List Nat) (f : Nat → Rat) : lsum (rot1 l) f = lsum l f := by
  cases l with
  | nil => rfl
  | cons a l =>
    show lsum (l ++ [a]) f = f a + lsum l f
    rw [lsum_append]; show lsum l f + (f a + 0) = f a + lsum l f; grind

/-- The star of `z` is closed: consecutive neighbours `w, w'` (counterclockwise) bound the face
`lf z w = lf w' z`. -/
def Cyclic (lf : Nat → Nat → Nat) (z : Nat) (l : List Nat) : Prop :=
  ∀ q ∈ List.zip l (rot1 l), lf q.2 z = lf z q.1

/-- Around a closed star, the faces on the left of `z → w` and on the left of `w → z` are the same
faces (counted once each). -/
theorem cyc_sum (lf : Nat → Nat → Nat) (z : Nat) (l : List Nat) (h : Cyclic lf z l) (g : Nat → Rat) :
    lsum l (fun w => g (lf w z)) = lsum l (fun w => g (lf z w)) := by
  have hlen : l.length = (rot1 l).length := (rot1_length l).symm
  rw [← lsum_rot1 l (fun w => g (lf w z)), ← psum_zip_snd l (rot1 l) hlen (fun w => g (lf w z)),
    ← psum_zip_fst l (rot1 l) hlen (fun w => g (lf z w))]
  apply psum_congr; intro q hq; show g (lf q.2 z) = g (lf z q.1); rw [h q hq]

/-! ## 3. Rotation rates, the edge motions `σ`, and `φ` -/

variable (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat)

/-- Rotation rate of the field of `F` along the edge `zw`: `det(e, ΔU_F)/|e|²`, `e = p_w − p_z`. -/
def rotOf (F z w : Nat) : Rat :=
  det (sub (pos w) (pos z)) (sub (u F w) (u F z)) / sq (sub (pos w) (pos z))

/-- `det(e₀, σ_F(z,w)(p))`, `σ_F(z,w)(p) = U_F(z) + ω_F(z,w) J(p − p_z)`
(note `det(e₀, J v) = e₀·v`). -/
def sigS (e0 p : Point Rat) (F z w : Nat) : Rat :=
  det e0 (u F z) + rotOf pos u F z w * dot e0 (sub p (pos z))

/-- `det(e₀, φ(z,w)(p))`, `φ(z,w) = σ_{lf w z}(z,w) − σ_{lf z w}(z,w)`. -/
def Phi (e0 p : Point Rat) (z w : Nat) : Rat :=
  sigS pos u e0 p (lf w z) z w - sigS pos u e0 p (lf z w) z w

/-- First-order curvature at `z` as the sum of the transition rotations across the edges of its star:
`κ_z = Σ_{w} (ω_{lf z w}(z,w) − ω_{lf w z}(z,w))`. -/
def kap (z : Nat) (l : List Nat) : Rat :=
  lsum l (fun w => rotOf pos u (lf z w) z w - rotOf pos u (lf w z) z w)

/-- The score `q(p) = Σ_{z∈S} κ_z e₀·(p − p_z)`. -/
def qS (nb : Nat → List Nat) (S : List Nat) (e0 p : Point Rat) : Rat :=
  lsum S (fun z => kap pos u lf z (nb z) * dot e0 (sub p (pos z)))

/-- Equal normal strain on the edge `zw` in its two faces, and a nondegenerate edge. -/
def EdgeCompat (z w : Nat) : Prop :=
  sq (sub (pos w) (pos z)) ≠ 0 ∧
    dot (sub (pos w) (pos z)) (sub (u (lf z w) w) (u (lf z w) z)) =
      dot (sub (pos w) (pos z)) (sub (u (lf w z) w) (u (lf w z) z))

theorem rotOf_symm (F z w : Nat) : rotOf pos u F w z = rotOf pos u F z w := by
  unfold rotOf
  have h1 : det (sub (pos z) (pos w)) (sub (u F z) (u F w)) =
      det (sub (pos w) (pos z)) (sub (u F w) (u F z)) := by unfold det sub; grind
  have h2 : sq (sub (pos z) (pos w)) = sq (sub (pos w) (pos z)) := by unfold sq dot sub; grind
  rw [h1, h2]

/-- On a hinge (both faces' fields agree at both ends) `φ = 0`. -/
theorem hinge_zero (e0 p : Point Rat) (z w : Nat)
    (h1 : u (lf z w) z = u (lf w z) z) (h2 : u (lf z w) w = u (lf w z) w) :
    Phi pos u lf e0 p z w = 0 := by
  unfold Phi sigS rotOf; rw [h1, h2]; grind

/-- Inside `S`: `φ(z,w) + φ(w,z) = 0` (equal normal strain). -/
theorem pair_antisymm (e0 p : Point Rat) (z w : Nat) (hc : EdgeCompat pos u lf z w) :
    Phi pos u lf e0 p z w + Phi pos u lf e0 p w z = 0 := by
  obtain ⟨hsq, hdot⟩ := hc
  unfold Phi sigS
  rw [rotOf_symm pos u (lf z w) z w, rotOf_symm pos u (lf w z) z w]
  unfold rotOf
  generalize hA : lf z w = A at hdot ⊢
  generalize hB : lf w z = B at hdot ⊢
  generalize he : sub (pos w) (pos z) = e at hsq hdot ⊢
  have hd : dot e (sub (sub (u A w) (u A z)) (sub (u B w) (u B z))) = 0 := by
    unfold dot sub at hdot ⊢; grind
  have hp := perp_eq e _ hsq hd
  have hp1 := congrArg Prod.fst hp
  have hp2 := congrArg Prod.snd hp
  have hpw : sub p (pos w) = sub (sub p (pos z)) e := by
    rw [← he]; unfold sub; apply Prod.ext <;> simp only [] <;> grind
  rw [hpw]
  simp only [Rat.div_def] at hp1 hp2 ⊢
  generalize (sq e)⁻¹ = ι at hp1 hp2 ⊢
  simp only [det, dot, sub, smul, J] at hp1 hp2 ⊢
  grind

/-- **Closed star.** `Σ_{w ∈ nb z} φ(z,w)(p) = −κ_z J(p − p_z)` (after `det(e₀, ·)`). -/
theorem star_sum (e0 p : Point Rat) (z : Nat) (l : List Nat) (h : Cyclic lf z l) :
    lsum l (Phi pos u lf e0 p z) = -(kap pos u lf z l) * dot e0 (sub p (pos z)) := by
  have hpt : ∀ w ∈ l, Phi pos u lf e0 p z w =
      (det e0 (u (lf w z) z) - det e0 (u (lf z w) z)) -
        (rotOf pos u (lf z w) z w - rotOf pos u (lf w z) z w) * dot e0 (sub p (pos z)) := by
    intro w _; unfold Phi sigS; grind
  rw [lsum_congr l _ _ hpt, lsum_sub, lsum_sub,
    cyc_sum lf z l h (fun F => det e0 (u F z)), lsum_mul]
  unfold kap; grind

/-! ## 4. The global cancellation and Lemma H2.1 -/

/-- **Global cancellation.** Summing `φ` over the stars of `S`, only the cut edge `x → y` survives. -/
theorem cut_sum (S : List Nat) (hS : S.Nodup) (nb : Nat → List Nat)
    (hnb : ∀ z ∈ S, (nb z).Nodup) (hsym : ∀ z ∈ S, ∀ w ∈ S, w ∈ nb z → z ∈ nb w)
    (x y : Nat) (hx : x ∈ S) (hy : y ∉ S) (hxy : y ∈ nb x)
    (hhinge : ∀ z ∈ S, ∀ w ∈ nb z, w ∉ S → ¬(z = x ∧ w = y) →
      u (lf z w) z = u (lf w z) z ∧ u (lf z w) w = u (lf w z) w)
    (hint : ∀ z ∈ S, ∀ w ∈ nb z, w ∈ S → EdgeCompat pos u lf z w) (e0 p : Point Rat) :
    lsum S (fun z => lsum (nb z) (Phi pos u lf e0 p z)) = Phi pos u lf e0 p x y := by
  -- split each star sum into the part inside `S` and the part outside
  have hsplit : ∀ z ∈ S, lsum (nb z) (Phi pos u lf e0 p z) =
      lsum S (fun w => if w ∈ nb z then Phi pos u lf e0 p z w else 0) +
        (if z = x then Phi pos u lf e0 p x y else 0) := by
    intro z hz
    have h1 : ∀ w ∈ nb z, Phi pos u lf e0 p z w =
        (if w ∈ S then Phi pos u lf e0 p z w else 0) +
          (if w = y then (if z = x then Phi pos u lf e0 p x y else 0) else 0) := by
      intro w hw
      by_cases hwS : w ∈ S
      · have : w ≠ y := fun h => hy (h ▸ hwS)
        simp [hwS, this, Rat.add_zero]
      · by_cases hzw : z = x ∧ w = y
        · obtain ⟨rfl, rfl⟩ := hzw; simp [hwS, Rat.zero_add]
        · obtain ⟨h1, h2⟩ := hhinge z hz w hw hwS hzw
          rw [hinge_zero pos u lf e0 p z w h1 h2]
          by_cases hwy : w = y
          · have : z ≠ x := fun h => hzw ⟨h, hwy⟩
            simp [hwy, this, Rat.add_zero]
          · simp [hwS, hwy, Rat.add_zero]
    rw [lsum_congr _ _ _ h1, lsum_add, lsum_filter_swap (nb z) S (hnb z hz) hS,
      lsum_ite_eq (nb z) (hnb z hz) y]
    by_cases hzx : z = x
    · subst hzx; simp [hxy]
    · simp [hzx, Rat.add_zero]
  have hif : (if x ∈ S then Phi pos u lf e0 p x y else 0) = Phi pos u lf e0 p x y := by simp [hx]
  rw [lsum_congr S _ _ hsplit, lsum_add, lsum_ite_eq S hS x, hif]
  have hanti : lsum S (fun z => lsum S (fun w => if w ∈ nb z then Phi pos u lf e0 p z w else 0)) = 0 := by
    apply lsum_antisymm; intro z hz w hw
    by_cases hwz : w ∈ nb z
    · have hzw : z ∈ nb w := hsym z hz w hw hwz
      have := pair_antisymm pos u lf e0 p z w (hint z hz w hwz hw)
      simp only [hwz, hzw, ite_true]; grind
    · have hzw : z ∉ nb w := fun h => hwz (hsym w hw z hz h)
      simp [hwz, hzw]
  rw [hanti, Rat.zero_add]

/-- **Cut holonomy, general form.** `det(e₀, φ(x,y)(p)) = −Σ_{z∈S} κ_z e₀·(p − p_z)`. -/
theorem cut_holonomy (S : List Nat) (hS : S.Nodup) (nb : Nat → List Nat)
    (hnb : ∀ z ∈ S, (nb z).Nodup) (hcyc : ∀ z ∈ S, Cyclic lf z (nb z))
    (hsym : ∀ z ∈ S, ∀ w ∈ S, w ∈ nb z → z ∈ nb w)
    (x y : Nat) (hx : x ∈ S) (hy : y ∉ S) (hxy : y ∈ nb x)
    (hhinge : ∀ z ∈ S, ∀ w ∈ nb z, w ∉ S → ¬(z = x ∧ w = y) →
      u (lf z w) z = u (lf w z) z ∧ u (lf z w) w = u (lf w z) w)
    (hint : ∀ z ∈ S, ∀ w ∈ nb z, w ∈ S → EdgeCompat pos u lf z w) (e0 p : Point Rat) :
    Phi pos u lf e0 p x y = -qS pos u lf nb S e0 p := by
  rw [← cut_sum pos u lf S hS nb hnb hsym x y hx hy hxy hhinge hint e0 p]
  unfold qS
  rw [← lsum_neg]
  apply lsum_congr; intro z hz
  rw [star_sum pos u lf e0 p z (nb z) (hcyc z hz)]; grind

/-- The point `(1−λ)a + λb`. -/
def ept (a b : Point Rat) (lam : Rat) : Point Rat := ((1-lam)*a.1 + lam*b.1, (1-lam)*a.2 + lam*b.2)

/-- On the line of the cut edge, `φ(x,y)` is `U_Rt − U_L` up to a multiple of `e`. -/
theorem phi_cut (x y : Nat) (hsq : sq (sub (pos y) (pos x)) ≠ 0) (lam : Rat) :
    Phi pos u lf (sub (pos y) (pos x)) (ept (pos x) (pos y) lam) x y =
      det (sub (pos y) (pos x))
        (sub (ept (u (lf y x) x) (u (lf y x) y) lam) (ept (u (lf x y) x) (u (lf x y) y) lam)) := by
  unfold Phi sigS rotOf
  generalize lf y x = R
  generalize lf x y = L
  have hR := Rat.div_mul_cancel (a := det (sub (pos y) (pos x)) (sub (u R y) (u R x))) hsq
  have hL := Rat.div_mul_cancel (a := det (sub (pos y) (pos x)) (sub (u L y) (u L x))) hsq
  generalize det (sub (pos y) (pos x)) (sub (u R y) (u R x)) / sq (sub (pos y) (pos x)) = ωR at hR ⊢
  generalize det (sub (pos y) (pos x)) (sub (u L y) (u L x)) / sq (sub (pos y) (pos x)) = ωL at hL ⊢
  simp only [det, dot, sq, sub, ept] at hR hL ⊢
  grind

/-- **FHT Lemma H2.1.** With `e = p_y − p_x`, `p = (1−λ)p_x + λp_y`, `L = lf x y`, `Rt = lf y x`:
`det(e, U_Rt(p) − U_L(p)) = −q(p)`, `q(p) = Σ_{z∈S} κ_z e·(p − p_z)`. -/
theorem h21_cut (S : List Nat) (hS : S.Nodup) (nb : Nat → List Nat)
    (hnb : ∀ z ∈ S, (nb z).Nodup) (hcyc : ∀ z ∈ S, Cyclic lf z (nb z))
    (hsym : ∀ z ∈ S, ∀ w ∈ S, w ∈ nb z → z ∈ nb w)
    (x y : Nat) (hx : x ∈ S) (hy : y ∉ S) (hxy : y ∈ nb x)
    (hhinge : ∀ z ∈ S, ∀ w ∈ nb z, w ∉ S → ¬(z = x ∧ w = y) →
      u (lf z w) z = u (lf w z) z ∧ u (lf z w) w = u (lf w z) w)
    (hint : ∀ z ∈ S, ∀ w ∈ nb z, w ∈ S → EdgeCompat pos u lf z w)
    (hsq : sq (sub (pos y) (pos x)) ≠ 0) (lam : Rat) :
    det (sub (pos y) (pos x))
        (sub (ept (u (lf y x) x) (u (lf y x) y) lam) (ept (u (lf x y) x) (u (lf x y) y) lam)) =
      -qS pos u lf nb S (sub (pos y) (pos x)) (ept (pos x) (pos y) lam) := by
  rw [← phi_cut pos u lf x y hsq lam]
  exact cut_holonomy pos u lf S hS nb hnb hcyc hsym x y hx hy hxy hhinge hint _ _

/-! ## 5. TT's `D1val` on the two cut sides -/

/-- `D1val` for `(L, Rt)` at the cut point is `det(e, U_Rt(p) − U_L(p))`. -/
theorem d1_cut_L (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (L Rt x y : Nat)
    (hLa : (Lay L).a = pos x) (hLb : (Lay L).b = pos y) (hRa : (Lay Rt).a = pos y) (hRb : (Lay Rt).b = pos x)
    (hV0 : V L 0 = u L x) (hV1 : V L 1 = u L y) (hW0 : V Rt 0 = u Rt y) (hW1 : V Rt 1 = u Rt x) (lam : Rat) :
    D1val Lay V L Rt H2W.e0 H2W.e1 (lam, 1 - lam, 0) =
      det (sub (pos y) (pos x)) (sub (ept (u Rt x) (u Rt y) lam) (ept (u L x) (u L y) lam)) := by
  unfold D1val
  rw [H2W.carry_e0, H2W.carry_e1, H2W.carry_e0, H2W.carry_e1]
  show det (sub (V L 1) (V L 0)) (sub (combination (Lay Rt) lam (1 - lam) 0) (Lay L).a) +
      det (sub (Lay L).b (Lay L).a) (sub (combination (cornerTri V Rt) lam (1 - lam) 0) (V L 0)) = _
  unfold combination cornerTri
  simp only []
  rw [hLa, hLb, hRa, hRb, hV0, hV1, hW0, hW1]
  simp only [det, sub, ept]; grind

/-- `D1val` for `(Rt, L)` at the cut point is also `det(e, U_Rt(p) − U_L(p))`. -/
theorem d1_cut_R (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (L Rt x y : Nat)
    (hLa : (Lay L).a = pos x) (hLb : (Lay L).b = pos y) (hRa : (Lay Rt).a = pos y) (hRb : (Lay Rt).b = pos x)
    (hV0 : V L 0 = u L x) (hV1 : V L 1 = u L y) (hW0 : V Rt 0 = u Rt y) (hW1 : V Rt 1 = u Rt x) (lam : Rat) :
    D1val Lay V Rt L H2W.e0 H2W.e1 (1 - lam, lam, 0) =
      det (sub (pos y) (pos x)) (sub (ept (u Rt x) (u Rt y) lam) (ept (u L x) (u L y) lam)) := by
  unfold D1val
  rw [H2W.carry_e0, H2W.carry_e1, H2W.carry_e0, H2W.carry_e1]
  show det (sub (V Rt 1) (V Rt 0)) (sub (combination (Lay L) (1 - lam) lam 0) (Lay Rt).a) +
      det (sub (Lay Rt).b (Lay Rt).a) (sub (combination (cornerTri V L) (1 - lam) lam 0) (V Rt 0)) = _
  unfold combination cornerTri
  simp only []
  rw [hLa, hLb, hRa, hRb, hV0, hV1, hW0, hW1]
  simp only [det, sub, ept]; grind

/-! ## 6. The curvature in gradient form, and the strain hypothesis -/

/-- **Curvature in gradient form.** If on the faces at `z` the field is `M_F + (rigid with rate
`ωk F`)`, `M_F e = (g_F·e/2) g_F`, and the two faces at each edge `zw` have the same gradient
component along it, then `κ_z = Σ_w ½ det(g_{lf w z}, g_{lf z w})`. -/
theorem kap_gradient (z : Nat) (l : List Nat) (hcyc : Cyclic lf z l) (g : Nat → Point Rat) (ωk : Nat → Rat)
    (hsq : ∀ w ∈ l, sq (sub (pos w) (pos z)) ≠ 0)
    (hdec : ∀ w ∈ l, ∀ F, (F = lf z w ∨ F = lf w z) →
      sub (u F w) (u F z) =
        add (smul (dot (g F) (sub (pos w) (pos z)) / 2) (g F)) (smul (ωk F) (J (sub (pos w) (pos z)))))
    (hg : ∀ w ∈ l, dot (g (lf z w)) (sub (pos w) (pos z)) = dot (g (lf w z)) (sub (pos w) (pos z))) :
    kap pos u lf z l = lsum l (fun w => det (g (lf w z)) (g (lf z w)) / 2) := by
  have hpt : ∀ w ∈ l, rotOf pos u (lf z w) z w - rotOf pos u (lf w z) z w =
      det (g (lf w z)) (g (lf z w)) / 2 + (ωk (lf z w) - ωk (lf w z)) := by
    intro w hw
    unfold rotOf
    rw [hdec w hw (lf z w) (Or.inl rfl), hdec w hw (lf w z) (Or.inr rfl)]
    have hs := hsq w hw
    have hgw := hg w hw
    generalize g (lf z w) = gA at hgw ⊢
    generalize g (lf w z) = gB at hgw ⊢
    generalize sub (pos w) (pos z) = e at hs hgw ⊢
    have hd : dot e (sub gA gB) = 0 := by simp only [dot, sub] at hgw ⊢; grind
    have hp := perp_eq e _ hs hd
    have hp1 := congrArg Prod.fst hp
    have hp2 := congrArg Prod.snd hp
    have hinv : sq e * (sq e)⁻¹ = 1 := Rat.mul_inv_cancel _ hs
    simp only [Rat.div_def] at hp1 hp2 ⊢
    generalize (sq e)⁻¹ = ι at hp1 hp2 hinv ⊢
    simp only [sq, det, dot, sub, smul, J, add] at hp1 hp2 hinv ⊢
    grind
  unfold kap
  rw [lsum_congr l _ _ hpt, lsum_add, lsum_sub, cyc_sum lf z l hcyc ωk]
  grind

/-- TT's edgewise strain with vertex heights `h` gives equal normal strain on a common edge. -/
theorem compat_of_strain (h : Nat → Rat) (z w : Nat) (hsq : sq (sub (pos w) (pos z)) ≠ 0)
    (hA : 2 * dot (sub (pos w) (pos z)) (sub (u (lf z w) w) (u (lf z w) z)) = (h w - h z) * (h w - h z))
    (hB : 2 * dot (sub (pos w) (pos z)) (sub (u (lf w z) w) (u (lf w z) z)) = (h w - h z) * (h w - h z)) :
    EdgeCompat pos u lf z w := ⟨hsq, by grind⟩

end ConvexUnfolding.SectionI.Fib.Hol
