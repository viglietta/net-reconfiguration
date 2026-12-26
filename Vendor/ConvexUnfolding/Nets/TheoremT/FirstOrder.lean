module

public import ConvexUnfolding.Nets.TheoremT.Statement

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Theorem T: first-order fields of a tree (FHT §4.1, AMB §1.6)

Module `ConvexUnfolding.Nets.TheoremT.FirstOrder`, namespace `ConvexUnfolding.SectionI.TheoremT`.

Fields are given by their values `V i k` at the three corners of the layout triangle `Lay i`.

Proved (over `ℚ`):

* `killing_face`: on a nondegenerate triangle, corner values `W` with `e·ΔW = 0` on all three edges are
  an infinitesimal motion `W_k = ω J P_k + b`, with the explicit `ω = det(e₁, ΔW₁)/|e₁|²`;
* **`field_diff_killing`**: two glued fields with the same strains (same `Hgt`, same `κ`) on a glued
  layout of nondegenerate triangles differ by **one** global infinitesimal motion `p ↦ ω J p + b`;
* **`D1_independent`**: hence `D1` (FHT §4.1) is the same for both (the motion contributes
  `ω (det(Jx, y) + det(x, Jy)) = 0`);
* **`D1_dilate`**: adding the dilation `p ↦ (κ/2) p` changes `D1` by exactly `κ·D0`;
* `dilate_glued`, `dilate_strain`: a glued field with strain coefficient `κ` becomes, after the
  dilation, a first-order field in FHT's sense (`κ = 0`); `dilate_firstOrder`.

So FHT's `D1` (field of the tree itself) is computable from any glued field with the right strains up to
a global dilation, by `D1_FHT = D1(V) + κ·D0`; for `D0 = 0` the two coincide.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SectionI.PropW

/-! ### One triangle -/

/-- Rotation rate of a corner-value field on one triangle (read off the edge `0 → 1`). -/
def omegaOf (P0 P1 W0 W1 : Point Rat) : Rat :=
  det (sub P1 P0) (sub W1 W0)/sq (sub P1 P0)

theorem J_dot (u : Point Rat) : dot u (J u)=0 := by
  unfold dot J; grind

/-- A vector orthogonal to a nonzero `e` is a multiple of `J e`. -/
theorem perp_eq (e d : Point Rat) (he : sq e≠0) (hd : dot e d=0) :
    d=smul (det e d/sq e) (J e) := by
  have hs : sq e=e.1*e.1+e.2*e.2 := rfl
  have hω : det e d/sq e*sq e=det e d := Rat.div_mul_cancel he
  generalize det e d/sq e=ω at hω
  unfold dot at hd
  unfold det at hω
  rw [hs] at hω he
  unfold smul J
  have k1 : (d.1-ω*(-e.2))*(e.1*e.1+e.2*e.2)=0 := by grind
  have k2 : (d.2-ω*e.1)*(e.1*e.1+e.2*e.2)=0 := by grind
  apply Prod.ext
  · rcases Rat.mul_eq_zero.mp k1 with h | h
    · show d.1=ω*(-e.2); grind
    · exact absurd h he
  · rcases Rat.mul_eq_zero.mp k2 with h | h
    · show d.2=ω*e.1; grind
    · exact absurd h he

/-- **Killing fields on one triangle.** -/
theorem killing_face (P0 P1 P2 W0 W1 W2 : Point Rat) (hnd : orient P0 P1 P2≠0)
    (h01 : dot (sub P1 P0) (sub W1 W0)=0) (h02 : dot (sub P2 P0) (sub W2 W0)=0)
    (h12 : dot (sub P2 P1) (sub W2 W1)=0) :
    ∀ k : Fin 3, ∀ Pk Wk : Point Rat,
      (k.val=0 → Pk=P0 ∧ Wk=W0) → (k.val=1 → Pk=P1 ∧ Wk=W1) → (k.val=2 → Pk=P2 ∧ Wk=W2) →
      sub Wk W0=smul (omegaOf P0 P1 W0 W1) (J (sub Pk P0)) := by
  have he1 : sq (sub P1 P0)≠0 := hinge_length_nonzero P0 P1 P2 hnd
  have hdet : det (sub P1 P0) (sub P2 P0)≠0 := hnd
  have he2 : sq (sub P2 P0)≠0 := by
    intro hz
    have hz' := (sq_zero_iff _).mp hz
    apply hdet
    unfold det; unfold sub zero at hz'
    have h1 : P2.1-P0.1=0 := congrArg Prod.fst hz'
    have h2 : P2.2-P0.2=0 := congrArg Prod.snd hz'
    show (P1.1-P0.1)*(P2.2-P0.2)-(P1.2-P0.2)*(P2.1-P0.1)=0
    rw [h1, h2]; grind
  have d1 := perp_eq (sub P1 P0) (sub W1 W0) he1 h01
  have d2 := perp_eq (sub P2 P0) (sub W2 W0) he2 h02
  -- the cross condition
  have hx : dot (sub P1 P0) (sub W2 W0)+dot (sub P2 P0) (sub W1 W0)=0 := by
    unfold dot sub at h01 h02 h12 ⊢; simp only [] at h01 h02 h12 ⊢; grind
  have homega : det (sub P2 P0) (sub W2 W0)/sq (sub P2 P0)=omegaOf P0 P1 W0 W1 := by
    unfold omegaOf
    generalize hw1 : det (sub P1 P0) (sub W1 W0)/sq (sub P1 P0)=w1 at d1
    generalize hw2 : det (sub P2 P0) (sub W2 W0)/sq (sub P2 P0)=w2 at d2
    rw [d1, d2] at hx
    have : (w2-w1)*det (sub P1 P0) (sub P2 P0)=0 := by
      simp only [dot, smul, J, det, sub] at hx ⊢; grind
    rcases Rat.mul_eq_zero.mp this with h | h
    · grind
    · exact absurd h hdet
  intro k Pk Wk hk0 hk1 hk2
  have hk : k.val=0 ∨ k.val=1 ∨ k.val=2 := by omega
  rcases hk with h | h | h
  · obtain ⟨rfl, rfl⟩ := hk0 h
    unfold sub smul J; apply Prod.ext <;> simp only [] <;> grind
  · obtain ⟨rfl, rfl⟩ := hk1 h
    exact d1
  · obtain ⟨rfl, rfl⟩ := hk2 h
    rw [← homega]; exact d2

/-- Corner-indexed form. -/
theorem killing_corner (t : Triangle Rat) (W : Fin 3 → Point Rat) (hnd : Nondegenerate t)
    (h : ∀ k l : Fin 3, dot (sub (corner t l) (corner t k)) (sub (W l) (W k))=0) (k : Fin 3) :
    W k=add (smul (omegaOf t.a t.b (W 0) (W 1)) (J (corner t k)))
      (sub (W 0) (smul (omegaOf t.a t.b (W 0) (W 1)) (J t.a))) := by
  have hk := killing_face t.a t.b t.c (W 0) (W 1) (W 2) hnd (h 0 1) (h 0 2) (h 1 2) k (corner t k) (W k)
    (fun hk => ⟨by rw [show k=0 from Fin.ext hk]; rfl, by rw [show k=0 from Fin.ext hk]⟩)
    (fun hk => ⟨by rw [show k=1 from Fin.ext hk]; rfl, by rw [show k=1 from Fin.ext hk]⟩)
    (fun hk => ⟨by rw [show k=2 from Fin.ext hk]; rfl, by rw [show k=2 from Fin.ext hk]⟩)
  generalize omegaOf t.a t.b (W 0) (W 1)=ω at hk ⊢
  simp only [sub, smul, J, add] at hk ⊢
  apply Prod.ext
  · have := congrArg Prod.fst hk; simp only [] at this ⊢; grind
  · have := congrArg Prod.snd hk; simp only [] at this ⊢; grind

/-- An infinitesimal motion vanishing at two distinct points vanishes. -/
theorem motion_two_points (ω b : Rat) (c : Point Rat) (P Q : Point Rat) (hPQ : P≠Q)
    (hP : add (smul ω (J P)) c=add (smul b (J P)) (add c (smul 0 P)))
    (hQ : add (smul ω (J Q)) c=add (smul b (J Q)) (add c (smul 0 Q))) : ω=b := by
  unfold add smul J at hP hQ
  have h1 := congrArg Prod.fst hP; have h2 := congrArg Prod.snd hP
  have h3 := congrArg Prod.fst hQ; have h4 := congrArg Prod.snd hQ
  simp only [] at h1 h2 h3 h4
  have e1 : (ω-b)*(P.2-Q.2)=0 := by grind
  have e2 : (ω-b)*(P.1-Q.1)=0 := by grind
  rcases Rat.mul_eq_zero.mp e1 with h | h
  · grind
  rcases Rat.mul_eq_zero.mp e2 with h' | h'
  · grind
  exact absurd (Prod.ext (by grind) (by grind)) hPQ

/-! ### Trees -/

section Tree
variable (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3) (Lay : Nat → Triangle Rat)

/-- Difference of two strain conditions: the difference field is edgewise rigid. -/
theorem strain_diff (Hgt : Nat → Fin 3 → Rat) (κ : Rat) (U V : Nat → Fin 3 → Point Rat)
    (hU : FieldStrain F Lay Hgt κ U) (hV : FieldStrain F Lay Hgt κ V) (i : Nat) (hi : i<F) (k l : Fin 3) :
    dot (sub (corner (Lay i) l) (corner (Lay i) k)) (sub (sub (U i l) (V i l)) (sub (U i k) (V i k)))=0 := by
  have h1 := hU i hi k l
  have h2 := hV i hi k l
  unfold dot sub at h1 h2 ⊢; simp only [] at h1 h2 ⊢; grind

/-- Per-face rotation rate of the difference field. -/
def omegaD (U V : Nat → Fin 3 → Point Rat) (i : Nat) : Rat :=
  omegaOf (Lay i).a (Lay i).b (sub (U i 0) (V i 0)) (sub (U i 1) (V i 1))

/-- Per-face translation of the difference field. -/
def transD (U V : Nat → Fin 3 → Point Rat) (i : Nat) : Point Rat :=
  sub (sub (U i 0) (V i 0)) (smul (omegaD Lay U V i) (J (Lay i).a))

theorem face_motion (Hgt : Nat → Fin 3 → Rat) (κ : Rat) (U V : Nat → Fin 3 → Point Rat)
    (hnd : ∀ i, i<F → Nondegenerate (Lay i))
    (hU : FieldStrain F Lay Hgt κ U) (hV : FieldStrain F Lay Hgt κ V) (i : Nat) (hi : i<F) (k : Fin 3) :
    sub (U i k) (V i k)=add (smul (omegaD Lay U V i) (J (corner (Lay i) k))) (transD Lay U V i) :=
  killing_corner (Lay i) (fun k => sub (U i k) (V i k)) (hnd i hi)
    (fun k l => strain_diff F Lay Hgt κ U V hU hV i hi k l) k

/-- **Two glued fields with the same strains differ by one global infinitesimal motion.** -/
theorem field_diff_killing (Hgt : Nat → Fin 3 → Rat) (κ : Rat) (U V : Nat → Fin 3 → Point Rat)
    (htree : TreeGlued F parent left right Lay) (hnd : ∀ i, i<F → Nondegenerate (Lay i))
    (hUg : FieldGlued F parent left right U) (hVg : FieldGlued F parent left right V)
    (hU : FieldStrain F Lay Hgt κ U) (hV : FieldStrain F Lay Hgt κ V) :
    ∀ i, i<F → omegaD Lay U V i=omegaD Lay U V 0 ∧ transD Lay U V i=transD Lay U V 0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases h0 : i=0
    · subst h0; exact ⟨rfl, rfl⟩
    have hi0 : 0<i := by omega
    obtain ⟨hp, ha, hb⟩ := htree i hi0 hi
    have hpF : parent i<F := by omega
    obtain ⟨ihω, iht⟩ := ih (parent i) hp hpF
    obtain ⟨hU0, hU1⟩ := hUg i hi0 hi
    obtain ⟨hV0, hV1⟩ := hVg i hi0 hi
    -- the two motions agree at the two hinge corners
    have m0 := face_motion F Lay Hgt κ U V hnd hU hV i hi 0
    have m1 := face_motion F Lay Hgt κ U V hnd hU hV i hi 1
    have p0 := face_motion F Lay Hgt κ U V hnd hU hV (parent i) hpF (left i)
    have p1 := face_motion F Lay Hgt κ U V hnd hU hV (parent i) hpF (right i)
    rw [hU0, hV0, p0] at m0
    rw [hU1, hV1, p1] at m1
    have ca : corner (Lay i) 0=(Lay i).a := rfl
    have cb : corner (Lay i) 1=(Lay i).b := rfl
    rw [ca, ha] at m0
    rw [cb, hb] at m1
    have hPQ : corner (Lay (parent i)) (left i)≠corner (Lay (parent i)) (right i) := by
      intro he
      have hn := hnd i hi
      unfold Nondegenerate at hn
      rw [ha, hb, he] at hn
      apply hn; unfold orient; grind
    -- equal rotation rates
    have hω : omegaD Lay U V i=omegaD Lay U V (parent i) := by
      generalize omegaD Lay U V i=a at m0 m1
      generalize omegaD Lay U V (parent i)=b at m0 m1
      generalize transD Lay U V i=c at m0 m1
      generalize transD Lay U V (parent i)=d at m0 m1
      generalize corner (Lay (parent i)) (left i)=P at m0 m1 hPQ
      generalize corner (Lay (parent i)) (right i)=Q at m0 m1 hPQ
      unfold add smul J at m0 m1
      have h1 := congrArg Prod.fst m0; have h2 := congrArg Prod.snd m0
      have h3 := congrArg Prod.fst m1; have h4 := congrArg Prod.snd m1
      simp only [] at h1 h2 h3 h4
      have e1 : (a-b)*(P.2-Q.2)=0 := by grind
      have e2 : (a-b)*(P.1-Q.1)=0 := by grind
      rcases Rat.mul_eq_zero.mp e1 with h | h
      · grind
      rcases Rat.mul_eq_zero.mp e2 with h' | h'
      · grind
      exact absurd (Prod.ext (by grind) (by grind)) hPQ
    have ht : transD Lay U V i=transD Lay U V (parent i) := by
      rw [hω] at m0
      unfold add at m0
      apply Prod.ext
      · have := congrArg Prod.fst m0; simp only [] at this; grind
      · have := congrArg Prod.snd m0; simp only [] at this; grind
    exact ⟨hω.trans ihω, ht.trans iht⟩

end Tree

/-! ### `D1` -/

theorem corner0 (t : Triangle Rat) : corner t 0=t.a := rfl
theorem corner1 (t : Triangle Rat) : corner t 1=t.b := rfl
theorem corner2 (t : Triangle Rat) : corner t 2=t.c := rfl

theorem carry_add (t s : Triangle Rat) (w : Rat × Rat × Rat) :
    carry ⟨add t.a s.a, add t.b s.b, add t.c s.c⟩ w=add (carry t w) (carry s w) := by
  unfold carry combination add; apply Prod.ext <;> simp only [] <;> grind

/-- `D1` is linear in the field. -/
theorem D1_sub (Lay : Nat → Triangle Rat) (U V : Nat → Fin 3 → Point Rat) (f g : Nat)
    (wa wb wc : Rat × Rat × Rat) :
    D1val Lay U f g wa wb wc=D1val Lay V f g wa wb wc+D1val Lay (fun i k => sub (U i k) (V i k)) f g wa wb wc := by
  unfold D1val carry combination cornerTri det sub
  simp only []
  grind

/-- `D1` of an infinitesimal motion vanishes. -/
theorem D1_motion (Lay : Nat → Triangle Rat) (W : Nat → Fin 3 → Point Rat) (ω : Rat) (b : Point Rat)
    (f g : Nat) (wa wb wc : Rat × Rat × Rat) (ha : Bary wa) (hb : Bary wb) (hc : Bary wc)
    (hW : ∀ i k, (i=f ∨ i=g) → W i k=add (smul ω (J (corner (Lay i) k))) b) :
    D1val Lay W f g wa wb wc=0 := by
  have hf0 := hW f 0 (Or.inl rfl); have hf1 := hW f 1 (Or.inl rfl); have hf2 := hW f 2 (Or.inl rfl)
  have hg0 := hW g 0 (Or.inr rfl); have hg1 := hW g 1 (Or.inr rfl); have hg2 := hW g 2 (Or.inr rfl)
  unfold Bary at ha hb hc
  unfold D1val cornerTri
  rw [hf0, hf1, hf2, hg0, hg1, hg2]
  simp only [corner0, corner1, corner2]
  unfold carry combination add smul J det sub
  simp only []
  generalize wa.1=a1 at *; generalize wa.2.1=a2 at *; generalize wa.2.2=a3 at *
  generalize wb.1=b1 at *; generalize wb.2.1=b2 at *; generalize wb.2.2=b3 at *
  generalize wc.1=c1 at *; generalize wc.2.1=c2 at *; generalize wc.2.2=c3 at *
  have ea : a3=1-a1-a2 := by grind
  have eb : b3=1-b1-b2 := by grind
  have ec : c3=1-c1-c2 := by grind
  subst ea eb ec
  grind

/-- **`D1` does not depend on the choice of the field (same strains).** -/
theorem D1_independent (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (Lay : Nat → Triangle Rat) (Hgt : Nat → Fin 3 → Rat) (κ : Rat) (U V : Nat → Fin 3 → Point Rat)
    (htree : TreeGlued F parent left right Lay) (hnd : ∀ i, i<F → Nondegenerate (Lay i))
    (hUg : FieldGlued F parent left right U) (hVg : FieldGlued F parent left right V)
    (hU : FieldStrain F Lay Hgt κ U) (hV : FieldStrain F Lay Hgt κ V)
    (f g : Nat) (hf : f<F) (hg : g<F) (wa wb wc : Rat × Rat × Rat) (ha : Bary wa) (hb : Bary wb)
    (hc : Bary wc) :
    D1val Lay U f g wa wb wc=D1val Lay V f g wa wb wc := by
  rw [D1_sub Lay U V f g wa wb wc]
  have hall := field_diff_killing F parent left right Lay Hgt κ U V htree hnd hUg hVg hU hV
  rw [D1_motion Lay (fun i k => sub (U i k) (V i k)) (omegaD Lay U V 0) (transD Lay U V 0) f g wa wb wc
    ha hb hc]
  · grind
  · intro i k hi
    have hiF : i<F := by rcases hi with rfl | rfl <;> assumption
    obtain ⟨h1, h2⟩ := hall i hiF
    rw [← h1, ← h2]
    exact face_motion F Lay Hgt κ U V hnd hU hV i hiF k

/-- **Dilation changes `D1` by `κ·D0`.** -/
theorem D1_dilate (κ : Rat) (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (f g : Nat)
    (wa wb wc : Rat × Rat × Rat) (ha : Bary wa) (hb : Bary wb) (hc : Bary wc) :
    D1val Lay (dilate κ Lay V) f g wa wb wc=D1val Lay V f g wa wb wc+κ*Dval Lay f g wa wb wc := by
  unfold Bary at ha hb hc
  unfold D1val Dval dilate cornerTri
  simp only [corner0, corner1, corner2]
  unfold carry combination add smul det sub
  simp only []
  generalize wa.1=a1 at *; generalize wa.2.1=a2 at *; generalize wa.2.2=a3 at *
  generalize wb.1=b1 at *; generalize wb.2.1=b2 at *; generalize wb.2.2=b3 at *
  generalize wc.1=c1 at *; generalize wc.2.1=c2 at *; generalize wc.2.2=c3 at *
  have ea : a3=1-a1-a2 := by grind
  have eb : b3=1-b1-b2 := by grind
  have ec : c3=1-c1-c2 := by grind
  subst ea eb ec
  grind

theorem dilate_glued (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (Lay : Nat → Triangle Rat) (κ : Rat) (V : Nat → Fin 3 → Point Rat)
    (htree : TreeGlued F parent left right Lay) (hV : FieldGlued F parent left right V) :
    FieldGlued F parent left right (dilate κ Lay V) := by
  intro i hi0 hi
  obtain ⟨_, ha, hb⟩ := htree i hi0 hi
  obtain ⟨h0, h1⟩ := hV i hi0 hi
  unfold dilate
  refine ⟨?_, ?_⟩
  · rw [h0]; show add _ (smul (κ/2) (Lay i).a)=_; rw [ha]
  · rw [h1]; show add _ (smul (κ/2) (Lay i).b)=_; rw [hb]

theorem dilate_strain (F : Nat) (Lay : Nat → Triangle Rat) (Hgt : Nat → Fin 3 → Rat) (κ : Rat)
    (V : Nat → Fin 3 → Point Rat) (hV : FieldStrain F Lay Hgt κ V) :
    FieldStrain F Lay Hgt 0 (dilate κ Lay V) := by
  intro i hi k l
  have h := hV i hi k l
  unfold dilate
  rw [← h]
  generalize corner (Lay i) l=P at *
  generalize corner (Lay i) k=Q at *
  simp only [sq, dot, sub, add, smul]; grind

/-- **A glued field with strain coefficient `κ`, dilated, is a first-order field of the tree.** -/
theorem dilate_firstOrder (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (Lay : Nat → Triangle Rat) (Hgt : Nat → Fin 3 → Rat) (κ : Rat) (V : Nat → Fin 3 → Point Rat)
    (htree : TreeGlued F parent left right Lay) (hVg : FieldGlued F parent left right V)
    (hV : FieldStrain F Lay Hgt κ V) :
    FirstOrderField F parent left right Lay Hgt (dilate κ Lay V) :=
  ⟨dilate_glued F parent left right Lay κ V htree hVg, dilate_strain F Lay Hgt κ V hV⟩

/-- **FHT's `D1` from a scaled field.** If `U` is any first-order field of the tree and `V` a glued
field with strain coefficient `κ`, then `D1(U) = D1(V) + κ·D0`. -/
theorem D1_of_scaled (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (Lay : Nat → Triangle Rat) (Hgt : Nat → Fin 3 → Rat) (κ : Rat) (U V : Nat → Fin 3 → Point Rat)
    (htree : TreeGlued F parent left right Lay) (hnd : ∀ i, i<F → Nondegenerate (Lay i))
    (hU : FirstOrderField F parent left right Lay Hgt U)
    (hVg : FieldGlued F parent left right V) (hV : FieldStrain F Lay Hgt κ V)
    (f g : Nat) (hf : f<F) (hg : g<F) (wa wb wc : Rat × Rat × Rat) (ha : Bary wa) (hb : Bary wb)
    (hc : Bary wc) :
    D1val Lay U f g wa wb wc=D1val Lay V f g wa wb wc+κ*Dval Lay f g wa wb wc := by
  have hd := dilate_firstOrder F parent left right Lay Hgt κ V htree hVg hV
  rw [D1_independent F parent left right Lay Hgt 0 U (dilate κ Lay V) htree hnd hU.1 hd.1 hU.2 hd.2
    f g hf hg wa wb wc ha hb hc]
  exact D1_dilate κ Lay V f g wa wb wc ha hb hc

end ConvexUnfolding.SectionI.TheoremT
