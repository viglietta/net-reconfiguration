module

public import ConvexUnfolding.Nets.Validation.BitsSchedule
public import ConvexUnfolding.Nets.Validation.RefBridge
public import ConvexUnfolding.Nets.PropW.FaceTT

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# (R-bits) from footprint bits `Cp`: lower bounds for footprint determinants and hinge lengths

Module `ConvexUnfolding.Nets.TheoremT.RBits`, namespace `ConvexUnfolding.SectionI.TheoremT`.

**What is proved.**
* `pos_int_gap`: a positive rational `q` with `q·M` an integer, `0 < M ≤ 2^m`, satisfies `2^-m ≤ q`.
* `det2_gap`, `sq2_gap` (planar (R-bits)): for three points whose `x`, `y` coordinates have at most `C` bits
  (`Con.ratBits`), a positive footprint determinant `det(p1−p0, p2−p0)` is `≥ 2^-(6C)` and a positive squared
  edge length `|p1−p0|²` is `≥ 2^-(8C)`. This is the 2D analogue of VAL's `orient_gap` and uses only the
  projected bits, as FHT's (R-bits) `det ≥ 2^-6Cp` does.
* `refPoint_xy_bits`: every reference vertex has projected coordinates of at most `Con.Cp o` bits.
* `facet_corners_ref`: the reference corners `f.value 0` of every facet `f ∈ o.facets` of `Con.reference H x`
  are reference points `Con.refPoint o v` of labels `v < Con.vertexCount o`.
* **`facet_rbits`**: for every facet `f ∈ o.facets` with positively oriented reference footprint,
  `2^-(6 Cp) ≤ det (faceU (f.value 0)) (faceV (f.value 0))` and `2^-(8 Cp) ≤ sq (faceU (f.value 0))`.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.TheoremT

open ConvexUnfolding.PlaneRigidity ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SectionI.PropW

/-- `q` is an integer (as a rational). -/
def IsIntQ (q : Rat) : Prop := ∃ z : Int, q=(z : Rat)

theorem isIntQ_add (a b : Rat) (ha : IsIntQ a) (hb : IsIntQ b) : IsIntQ (a+b) := by
  obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb; exact ⟨x+y, by rw [Rat.intCast_add]⟩

theorem isIntQ_sub (a b : Rat) (ha : IsIntQ a) (hb : IsIntQ b) : IsIntQ (a-b) := by
  obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb; exact ⟨x-y, by rw [Rat.intCast_sub]⟩

theorem isIntQ_mul (a b : Rat) (ha : IsIntQ a) (hb : IsIntQ b) : IsIntQ (a*b) := by
  obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb; exact ⟨x*y, by rw [Rat.intCast_mul]⟩

theorem isIntQ_nat (n : Nat) : IsIntQ (n : Rat) := ⟨n, by rw [Rat.intCast_natCast]⟩

theorem isIntQ_num (q : Rat) : IsIntQ (q*(q.den : Rat)) := ⟨q.num, Val.rat_mul_den q⟩

/-- A positive rational whose multiple by `0 < M ≤ 2^m` is an integer is at least `2^-m`. -/
theorem pos_int_gap (q M : Rat) (m : Nat) (hq : 0<q) (hM0 : 0<M) (hM : M ≤ power m) (hz : IsIntQ (q*M)) :
    1/power m ≤ q := by
  obtain ⟨z, hz⟩ := hz
  have hpos : (0:Rat)<(z : Rat) := by rw [← hz]; exact Rat.mul_pos hq hM0
  have hz1 : (1:Rat) ≤ (z : Rat) := by
    have h0 : (0:Int)<z := Rat.intCast_lt_intCast.mp (by rw [Rat.intCast_zero]; exact hpos)
    have := Rat.intCast_le_intCast.mpr (show (1:Int) ≤ z by omega)
    rwa [Rat.intCast_one] at this
  have hP := power_pos m
  have hδ : (1/power m)*power m=1 := by have := power_ne_zero m; grind
  apply Classical.byContradiction
  intro hc
  have hlt : q<1/power m := by grind
  have m1 := Rat.mul_le_mul_of_nonneg_left hM (Rat.le_of_lt hq)
  have m2 := Rat.mul_lt_mul_of_pos_right hlt hP
  grind

theorem nat_lt_power (n C : Nat) (h : n<2^C) : (n : Rat) ≤ power C := by
  rw [← Val.natCast_two_pow]; exact_mod_cast Nat.le_of_lt h

theorem den_pos_rat (q : Rat) : (0:Rat)<(q.den : Rat) := by
  have := Nat.pos_of_ne_zero q.den_nz; exact_mod_cast this

/-- Ring identity: the footprint determinant times the six denominators. -/
theorem det2_scaled (x0 x1 x2 y0 y1 y2 d0 d1 d2 e0 e1 e2 : Rat) :
    ((x1-x0)*(y2-y0)-(y1-y0)*(x2-x0))*(d0*d1*d2*(e0*e1*e2))=
      (x1*d1)*(y2*e2)*(d0*d2*e0*e1)-(x1*d1)*(y0*e0)*(d0*d2*e1*e2)-(x0*d0)*(y2*e2)*(d1*d2*e0*e1)-
      (y1*e1)*(x2*d2)*(d0*d1*e0*e2)+(y1*e1)*(x0*d0)*(d1*d2*e0*e2)+(y0*e0)*(x2*d2)*(d0*d1*e1*e2) := by
  grind

/-- Ring identity: the squared edge length times the squared four denominators. -/
theorem sq2_scaled (x0 x1 y0 y1 d0 d1 e0 e1 : Rat) :
    ((x1-x0)*(x1-x0)+(y1-y0)*(y1-y0))*((d0*d1*(e0*e1))*(d0*d1*(e0*e1)))=
      ((x1*d1)*d0-(x0*d0)*d1)*((x1*d1)*d0-(x0*d0)*d1)*((e0*e1)*(e0*e1))+
      ((y1*e1)*e0-(y0*e0)*e1)*((y1*e1)*e0-(y0*e0)*e1)*((d0*d1)*(d0*d1)) := by
  grind

theorem prod_le_power (a b c : Rat) (C : Nat) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ power C) (hb : b ≤ power C)
    (hc : c ≤ power C) : a*b*c ≤ power (3*C) := by
  rw [show 3*C=C+C+C by omega, power_add, power_add]
  have hP := power_pos C
  have m1 := Rat.mul_le_mul_of_nonneg_left hb ha0
  have m2 := Rat.mul_le_mul_of_nonneg_right ha (Rat.le_of_lt hP)
  have hab : a*b ≤ power C*power C := Rat.le_trans m1 (by grind)
  have m3 := Rat.mul_le_mul_of_nonneg_left hc (Rat.mul_nonneg ha0 hb0)
  have m4 := Rat.mul_le_mul_of_nonneg_right hab (Rat.le_of_lt hP)
  exact Rat.le_trans m3 m4

/-- **Planar (R-bits), determinant.** -/
theorem det2_gap (x0 x1 x2 y0 y1 y2 : Rat) (C : Nat) (hx0 : Con.ratBits x0 ≤ C) (hx1 : Con.ratBits x1 ≤ C)
    (hx2 : Con.ratBits x2 ≤ C) (hy0 : Con.ratBits y0 ≤ C) (hy1 : Con.ratBits y1 ≤ C) (hy2 : Con.ratBits y2 ≤ C)
    (hpos : 0<(x1-x0)*(y2-y0)-(y1-y0)*(x2-x0)) :
    1/power (6*C) ≤ (x1-x0)*(y2-y0)-(y1-y0)*(x2-x0) := by
  have hd0 := den_pos_rat x0; have hd1 := den_pos_rat x1; have hd2 := den_pos_rat x2
  have he0 := den_pos_rat y0; have he1 := den_pos_rat y1; have he2 := den_pos_rat y2
  apply pos_int_gap _ ((x0.den : Rat)*(x1.den : Rat)*(x2.den : Rat)*((y0.den : Rat)*(y1.den : Rat)*(y2.den : Rat)))
    _ hpos
  · exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hd0 hd1) hd2) (Rat.mul_pos (Rat.mul_pos he0 he1) he2)
  · rw [show 6*C=3*C+3*C by omega, power_add]
    have a := prod_le_power _ _ _ C (Rat.le_of_lt hd0) (Rat.le_of_lt hd1)
      (nat_lt_power _ _ (Val.den_lt_of_ratBits _ _ hx0)) (nat_lt_power _ _ (Val.den_lt_of_ratBits _ _ hx1))
      (nat_lt_power _ _ (Val.den_lt_of_ratBits _ _ hx2))
    have b := prod_le_power _ _ _ C (Rat.le_of_lt he0) (Rat.le_of_lt he1)
      (nat_lt_power _ _ (Val.den_lt_of_ratBits _ _ hy0)) (nat_lt_power _ _ (Val.den_lt_of_ratBits _ _ hy1))
      (nat_lt_power _ _ (Val.den_lt_of_ratBits _ _ hy2))
    have m1 := Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos hd0 hd1) hd2))
    have m2 := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt (power_pos (3*C)))
    exact Rat.le_trans m1 m2
  · rw [det2_scaled]
    have I := fun (q : Rat) => isIntQ_num q
    have N := fun (n : Nat) => isIntQ_nat n
    repeat' first
      | exact I _ | exact N _
      | apply isIntQ_add | apply isIntQ_sub | apply isIntQ_mul

/-- **Planar (R-bits), squared edge length.** -/
theorem sq2_gap (x0 x1 y0 y1 : Rat) (C : Nat) (hx0 : Con.ratBits x0 ≤ C) (hx1 : Con.ratBits x1 ≤ C)
    (hy0 : Con.ratBits y0 ≤ C) (hy1 : Con.ratBits y1 ≤ C)
    (hpos : 0<(x1-x0)*(x1-x0)+(y1-y0)*(y1-y0)) :
    1/power (8*C) ≤ (x1-x0)*(x1-x0)+(y1-y0)*(y1-y0) := by
  have hd0 := den_pos_rat x0; have hd1 := den_pos_rat x1
  have he0 := den_pos_rat y0; have he1 := den_pos_rat y1
  have hM0 : (0:Rat)<(x0.den : Rat)*(x1.den : Rat)*((y0.den : Rat)*(y1.den : Rat)) :=
    Rat.mul_pos (Rat.mul_pos hd0 hd1) (Rat.mul_pos he0 he1)
  apply pos_int_gap _ (((x0.den : Rat)*(x1.den : Rat)*((y0.den : Rat)*(y1.den : Rat)))*
    ((x0.den : Rat)*(x1.den : Rat)*((y0.den : Rat)*(y1.den : Rat)))) _ hpos (Rat.mul_pos hM0 hM0)
  · have pc := Rat.le_of_lt (power_pos C)
    have a0 := nat_lt_power _ _ (Val.den_lt_of_ratBits _ _ hx0)
    have a1 := nat_lt_power _ _ (Val.den_lt_of_ratBits _ _ hx1)
    have b0 := nat_lt_power _ _ (Val.den_lt_of_ratBits _ _ hy0)
    have b1 := nat_lt_power _ _ (Val.den_lt_of_ratBits _ _ hy1)
    have p1 : (x0.den : Rat)*(x1.den : Rat) ≤ power C*power C :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left a1 (Rat.le_of_lt hd0)) (Rat.mul_le_mul_of_nonneg_right a0 pc)
    have p2 : (y0.den : Rat)*(y1.den : Rat) ≤ power C*power C :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left b1 (Rat.le_of_lt he0)) (Rat.mul_le_mul_of_nonneg_right b0 pc)
    have pcc := Rat.mul_nonneg pc pc
    have p3 : (x0.den : Rat)*(x1.den : Rat)*((y0.den : Rat)*(y1.den : Rat)) ≤ (power C*power C)*(power C*power C) :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left p2 (Rat.le_of_lt (Rat.mul_pos hd0 hd1)))
        (Rat.mul_le_mul_of_nonneg_right p1 pcc)
    have p4 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left p3 (Rat.le_of_lt hM0))
      (Rat.mul_le_mul_of_nonneg_right p3 (Rat.mul_nonneg pcc pcc))
    rw [show 8*C=C+C+C+C+C+C+C+C by omega]
    simp only [power_add]
    grind
  · rw [show (x0.den : Rat)*(x1.den : Rat)*((y0.den : Rat)*(y1.den : Rat))=
      (x0.den : Rat)*(x1.den : Rat)*((y0.den : Rat)*(y1.den : Rat)) from rfl, sq2_scaled]
    have I := fun (q : Rat) => isIntQ_num q
    have N := fun (n : Nat) => isIntQ_nat n
    repeat' first
      | exact I _ | exact N _
      | apply isIntQ_add | apply isIntQ_sub | apply isIntQ_mul

/-! ## Reference vertices and facets -/

/-- Every reference vertex has projected coordinates of at most `Cp` bits. -/
theorem refPoint_xy_bits (o : SectionD.BinarySourceAssembly.Output) (v : Nat) (hv : v<Con.vertexCount o) :
    Con.ratBits (Con.refPoint o v).x ≤ Con.Cp o ∧ Con.ratBits (Con.refPoint o v).y ≤ Con.Cp o := by
  have hm : v∈List.range (Con.vertexCount o) := List.mem_range.mpr hv
  have hx := Con.le_maxList _ _ (List.mem_map_of_mem (f := fun v => max (Con.ratBits (Con.refPoint o v).x)
    (Con.ratBits (Con.refPoint o v).y)) hm)
  have e : Con.Cp o=Con.maxList ((List.range (Con.vertexCount o)).map fun v =>
      max (Con.ratBits (Con.refPoint o v).x) (Con.ratBits (Con.refPoint o v).y)) := rfl
  rw [e]
  exact ⟨Nat.le_trans (Nat.le_max_left _ _) hx, Nat.le_trans (Nat.le_max_right _ _) hx⟩

/-- The reference corners of every facet of `Con.reference H x` are reference points of labels in range. -/
theorem facet_corners_ref (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o)
    (f : LiteralStellarBirth.EFacet) (hf : f∈o.facets) :
    ∃ a b c, a<Con.vertexCount o ∧ b<Con.vertexCount o ∧ c<Con.vertexCount o ∧
      (f.value 0).p0=Con.refPoint o a ∧ (f.value 0).p1=Con.refPoint o b ∧ (f.value 0).p2=Con.refPoint o c := by
  have hro : Interface.referenceOf Con.relief x (SectionB.FiniteSchedule.compressionBits (H x))
      (1/power (SectionB.FiniteSchedule.reliefExponent (H x)))=some o := hr
  obtain ⟨p,hp,_,_,_,_,_,hread,_,_,_,_,hdom,hexpr,_⟩ := Con.construct_spec x src hx
    (SectionB.FiniteSchedule.compressionBits (H x)) (1/power (SectionB.FiniteSchedule.reliefExponent (H x)))
  have e := Con.output_unique _ _ _ o p hro hp
  subst e
  obtain ⟨hl, hz⟩ := Con.readFaces_zip _ _ _ hread
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  have hi' : i<(Con.facetLabels o).length := by rw [hl]; exact hi
  have hmem : ((Con.facetLabels o)[i], o.facets[i])∈(Con.facetLabels o).zip o.facets := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp only [List.length_zip]; omega, by simp only [List.getElem_zip]⟩
  have hrf := hz _ hmem
  obtain ⟨h0,h1,h2,_⟩ := (DictionaryAlgebra.readFacet_some _ _ _).mp hrf
  generalize (Con.facetLabels o)[i]=q at h0 h1 h2
  generalize o.facets[i]=g at h0 h1 h2 ⊢
  have inr : ∀ v e, (Con.pointStore o (SectionB.FiniteSchedule.compressionBits (H x))).points v=some e →
      v<Con.vertexCount o ∧ Con.refPoint o v=e.value 0 := by
    intro v e hv
    have hlt : v<Con.vertexCount o := by
      apply Classical.byContradiction
      intro hn
      rw [(hdom v).mpr hn] at hv
      cases hv
    refine ⟨hlt, ?_⟩
    rw [Val.refPoint_value]
    have hve : Con.vertexExpr o v=some e := (hexpr v hlt).trans hv
    show ((Con.vertexExpr o v).getD ⟨0,0,0⟩).value 0=e.value 0
    rw [hve]; rfl
  obtain ⟨a0, a1⟩ := inr _ _ h0
  obtain ⟨b0, b1⟩ := inr _ _ h1
  obtain ⟨c0, c1⟩ := inr _ _ h2
  exact ⟨_, _, _, a0, b0, c0, a1.symm, b1.symm, c1.symm⟩

/-- **(R-bits) for the facets of CON's reference**, from the projected bits `Cp` only. -/
theorem facet_rbits (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o)
    (f : LiteralStellarBirth.EFacet) (hf : f∈o.facets) (hpos : 0<det (faceU (f.value 0)) (faceV (f.value 0))) :
    1/power (6*Con.Cp o) ≤ det (faceU (f.value 0)) (faceV (f.value 0)) ∧
      1/power (8*Con.Cp o) ≤ sq (faceU (f.value 0)) := by
  obtain ⟨a, b, c, ha, hb, hc, e0, e1, e2⟩ := facet_corners_ref H x src hx o hr f hf
  obtain ⟨ax, ay⟩ := refPoint_xy_bits o a ha
  obtain ⟨bx, by'⟩ := refPoint_xy_bits o b hb
  obtain ⟨cx, cy⟩ := refPoint_xy_bits o c hc
  have hd : det (faceU (f.value 0)) (faceV (f.value 0))=
      ((Con.refPoint o b).x-(Con.refPoint o a).x)*((Con.refPoint o c).y-(Con.refPoint o a).y)-
      ((Con.refPoint o b).y-(Con.refPoint o a).y)*((Con.refPoint o c).x-(Con.refPoint o a).x) := by
    unfold det faceU faceV; rw [e0, e1, e2]
  have hs : sq (faceU (f.value 0))=
      ((Con.refPoint o b).x-(Con.refPoint o a).x)*((Con.refPoint o b).x-(Con.refPoint o a).x)+
      ((Con.refPoint o b).y-(Con.refPoint o a).y)*((Con.refPoint o b).y-(Con.refPoint o a).y) := by
    unfold sq dot faceU; rw [e0, e1]
  rw [hd] at hpos ⊢
  rw [hs]
  refine ⟨det2_gap _ _ _ _ _ _ _ ax bx cx ay by' cy hpos, ?_⟩
  apply sq2_gap _ _ _ _ _ ax bx ay by'
  -- a positive determinant forces a nonzero edge
  generalize (Con.refPoint o b).x-(Con.refPoint o a).x=u1 at hpos ⊢
  generalize (Con.refPoint o b).y-(Con.refPoint o a).y=u2 at hpos ⊢
  generalize (Con.refPoint o c).y-(Con.refPoint o a).y=v2 at hpos
  generalize (Con.refPoint o c).x-(Con.refPoint o a).x=v1 at hpos
  have q1 : 0 ≤ u1*u1 := square_nonnegative u1
  have q2 : 0 ≤ u2*u2 := square_nonnegative u2
  apply Classical.byContradiction
  intro hc
  have z1 : u1*u1=0 := by grind
  have z2 : u2*u2=0 := by grind
  have : u1=0 := by
    rcases Rat.mul_eq_zero.mp z1 with h | h <;> exact h
  have : u2=0 := by
    rcases Rat.mul_eq_zero.mp z2 with h | h <;> exact h
  subst_vars
  grind

end ConvexUnfolding.SectionI.TheoremT
