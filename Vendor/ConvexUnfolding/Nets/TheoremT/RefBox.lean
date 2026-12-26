module

public import ConvexUnfolding.Nets.TheoremT.SharpBits
public import ConvexUnfolding.Nets.Body.Closed
public import ConvexUnfolding.Nets.Fibers.ScoreSrcPos
public import ConvexUnfolding.Nets.PropW.BoxCert
public import ConvexUnfolding.Polyhedron.Source.SourceComparisonBounds
public import ConvexUnfolding.Nets.FixedSupport.FixedSupportAssembly

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The reference box: `|x|, |y| ≤ 2`, `|z| ≤ 4` at every reference point (hence `P = 16`)

Module `ConvexUnfolding.Nets.TheoremT.RefBox`, namespace `ConvexUnfolding.SectionI.TheoremT`.

**What is proved** (every `H`, every valid word `x`, `o` with `Con.reference H x = some o`):
* `vtab_box`: one `decide +kernel` Bool check over the 901 records of the table `Cert.vtab`:
  `|X| ≤ 2·dx`, `|Y| ≤ 2·dx` (sign-split numerators), `Σ (p+n)` of the five height numerators `≤ 2·dh`,
  `dm ≤ 7·dD`;
* `boxCoord_unit`: `0 ≤ boxCoord i T ≤ 1` for `T ≥ 1` (from `floorSqrt_bounds` and one literal inequality
  per root, `boxCoef_le`);
* `fixed_box`: the reference point of every fixed label (`sourceShift N j`, `j < 901`) lies in the box,
  from REF's `refPoint_box_reference` (closed form with the box point and `DOk`);
* `source_box`: the reference point of every source label `285+i`, `i < N`, lies in the box, from FIB's
  `SPos.refPoint_source` (sample points `(1/2, y, z)` of the actual source heights), the order `0 < y < rootY`
  and the comparison bound `HeightBound` (`actual_height_bound`);
* **`refPoint_box`**: `RBox (Con.refPoint o v)` for **every** label `v` (beyond the vertex range the point is
  `0`, REF's `refPoint_outside`; the cover is REF's `notSrc_shift`);
* **`facet_box`**: for every facet `f ∈ o.facets`: `n1 (faceU (f.value 0)) ≤ 8`, `n1 (faceV …) ≤ 8`,
  `|faceA …| ≤ 8`, `|faceB …| ≤ 8` (so the box hypotheses `hu hv ha hb : … ≤ 16` of `corT_con_body5` hold).

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.TheoremT

open ConvexUnfolding.PlaneRigidity ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionI.ReliefSelection

/-- The box of a reference point. -/
def RBox (p : RationalArea.Q3) : Prop := p.x.abs ≤ 2 ∧ p.y.abs ≤ 2 ∧ p.z.abs ≤ 4

/-- Bool form of the box of one table record. -/
def boxRecOK (r : VRec) : Bool :=
  decide (r.x.p ≤ 2*glob.dx) && decide (r.x.n ≤ 2*glob.dx) && decide (r.y.p ≤ 2*glob.dx) &&
  decide (r.y.n ≤ 2*glob.dx) &&
  decide (r.h0.p+r.h0.n+(r.g.p+r.g.n)+(r.b0.p+r.b0.n)+(r.b1.p+r.b1.n)+(r.b2.p+r.b2.n) ≤ 2*glob.dh) &&
  decide (r.dm ≤ 7*glob.dD)

/-- **Kernel check over the whole vertex table.** -/
theorem vtab_box : vtab.all boxRecOK=true := by decide +kernel

theorem boxRecOK_of (j : Nat) (r : VRec) (h : vtab[j]?=some r) : boxRecOK r=true :=
  List.all_eq_true.mp vtab_box r (List.mem_of_getElem? h)

/-! ## Signed numerators -/

theorem sp_cast (a : SP) : ((a.val : Int) : Rat)=(a.p : Rat)-(a.n : Rat) := by
  unfold SP.val; push_cast; rfl

theorem sp_abs (a : SP) : ((a.val : Int) : Rat).abs ≤ (a.p : Rat)+(a.n : Rat) := by
  rw [sp_cast]
  have h1 : (0:Rat) ≤ a.p := by exact_mod_cast Nat.zero_le _
  have h2 : (0:Rat) ≤ a.n := by exact_mod_cast Nat.zero_le _
  exact abs_le_of _ _ (by grind) (by grind)

theorem sp_bound (a : SP) (B : Nat) (hp : a.p ≤ B) (hn : a.n ≤ B) : ((a.val : Int) : Rat).abs ≤ (B : Rat) := by
  rw [sp_cast]
  have h1 : (0:Rat) ≤ a.p := by exact_mod_cast Nat.zero_le _
  have h2 : (0:Rat) ≤ a.n := by exact_mod_cast Nat.zero_le _
  have h3 : (a.p:Rat) ≤ B := by exact_mod_cast hp
  have h4 : (a.n:Rat) ≤ B := by exact_mod_cast hn
  exact abs_le_of _ _ (by grind) (by grind)

/-- `|t·v| ≤ |v|` for `|t| ≤ 1`. -/
theorem abs_mul_unit (t v : Rat) (ht : t.abs ≤ 1) : (t*v).abs ≤ v.abs := by
  have h := abs_mul_le t v
  have h2 := Rat.mul_le_mul_of_nonneg_right ht (abs_nonneg' v)
  grind

theorem abs_scale (v B c : Rat) (hc : 0<c) (h : v.abs ≤ B*c) : (v*(1/c)).abs ≤ B := by
  have hi : 0<1/c := by rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr hc
  have h1 := abs_mul_le v (1/c)
  have e : (1/c).abs=1/c := Rat.abs_of_nonneg (Rat.le_of_lt hi)
  rw [e] at h1
  have h2 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hi)
  have e2 : B*c*(1/c)=B := by
    rw [Rat.mul_assoc, Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel _ (Rat.ne_of_gt hc), Rat.mul_one]
  grind

/-! ## The box coordinates -/

/-- The literal bound on the three roots: `c_i·(ν·load_i + ηmax)/λ_i·2^700 ≤ 1`. -/
theorem boxCoef_le (i : Nat) :
    baselineFactor i*((nu*(baselineLoad i:Rat)+etaMax)/baselineLambda i)*(power 350*power 350) ≤ 1 := by
  rcases i with _ | _ | i
  · decide +kernel
  · decide +kernel
  · show baselineFactor 2*((nu*(baselineLoad 2:Rat)+etaMax)/baselineLambda 2)*(power 350*power 350) ≤ 1
    decide +kernel

theorem boxCoord_unit (i T : Nat) (hT : 1 ≤ T) : 0 ≤ boxCoord i T ∧ boxCoord i T ≤ 1 := by
  have hc := factor_pos i
  have hl := lambda_pos i
  have hli : 0 < (baselineLambda i)⁻¹ := Rat.inv_pos.mpr hl
  have he : 0 ≤ eta T := Rat.le_of_lt (eta_pos T hT)
  have hem := eta_le_max T hT
  have hn := nu_pos
  have hload : (0:Rat) ≤ (baselineLoad i:Rat) := by exact_mod_cast Nat.zero_le _
  have hnl : 0 ≤ nu*(baselineLoad i:Rat) := Rat.mul_nonneg (Rat.le_of_lt hn) hload
  have hd0 : 0 ≤ desired i T := by
    unfold desired; rw [Rat.div_def]; exact Rat.mul_nonneg (by grind) (Rat.le_of_lt hli)
  have hdle : desired i T ≤ (nu*(baselineLoad i:Rat)+etaMax)/baselineLambda i := by
    unfold desired; rw [Rat.div_def, Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt hli)
  have hq0 : 0 ≤ baselineFactor i*desired i T := Rat.mul_nonneg (Rat.le_of_lt hc) hd0
  obtain ⟨hr0, hrr, _⟩ := SourceRounding.floorSqrt_bounds _ (baselinePrecision T) hq0
  have hP := power_pos 350
  have hPP : 0 ≤ power 350*power 350 := Rat.mul_nonneg (Rat.le_of_lt hP) (Rat.le_of_lt hP)
  have hb : boxCoord i T=baselineRelief i T*power 350 := rfl
  have hrel : baselineRelief i T=SourceRounding.floorSqrt (baselineFactor i*desired i T) (baselinePrecision T) := rfl
  rw [← hrel] at hr0 hrr
  have ht0 : 0 ≤ boxCoord i T := by rw [hb]; exact Rat.mul_nonneg hr0 (Rat.le_of_lt hP)
  have hq1 : baselineFactor i*desired i T ≤
      baselineFactor i*((nu*(baselineLoad i:Rat)+etaMax)/baselineLambda i) :=
    Rat.mul_le_mul_of_nonneg_left hdle (Rat.le_of_lt hc)
  have htt : boxCoord i T*boxCoord i T ≤ 1 := by
    have e : boxCoord i T*boxCoord i T=(baselineRelief i T*baselineRelief i T)*(power 350*power 350) := by
      rw [hb]; grind
    have h1 := Rat.mul_le_mul_of_nonneg_right hrr hPP
    have h2 := Rat.mul_le_mul_of_nonneg_right hq1 hPP
    have h3 := boxCoef_le i
    rw [e]; exact Rat.le_trans h1 (Rat.le_trans h2 h3)
  refine ⟨ht0, ?_⟩
  by_cases h : boxCoord i T ≤ 1
  · exact h
  · have h1 : 1 < boxCoord i T := by grind
    have h2 := Rat.mul_lt_mul_of_pos_right h1 (by grind : (0:Rat) < boxCoord i T)
    grind

theorem abs_unit_of (t : Rat) (h0 : 0 ≤ t) (h1 : t ≤ 1) : t.abs ≤ 1 := abs_le_of _ _ (by grind) h1

/-! ## Fixed labels -/

/-- **Box at the fixed labels.** -/
theorem fixed_box (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o)
    (j : Nat) (hj : j<901) :
    RBox (Con.refPoint o (FixedGuardConstruction.sourceShift (Interface.srcN x) j)) := by
  obtain ⟨r, d, hrj, ⟨hd0, hdm⟩, hp⟩ := Con.RefSem.refPoint_box_reference H x src hx o hr j hj
  obtain ⟨_, hTe, _, _, _, _, _, hT0, hT1⟩ := Con.source_link x src hx _ _ o hr
  have hTn : 1 ≤ Interface.srcT x := by rw [← hTe]; exact hT0
  have hok := boxRecOK_of j r hrj
  simp only [boxRecOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hxp, hxn⟩, hyp⟩, hyn⟩, hh⟩, hdmD⟩ := hok
  rw [hp]
  have hdx : (0:Rat) < (glob.dx:Rat) := by exact_mod_cast glob_dx
  have hdh : (0:Rat) < (glob.dh:Rat) := by exact_mod_cast glob_dh
  have hdD : (0:Rat) < (glob.dD:Rat) := by exact_mod_cast (show 0 < glob.dD by decide +kernel)
  have c2 : ((2*glob.dx : Nat) : Rat)=2*(glob.dx:Rat) := by push_cast; rfl
  refine ⟨?_, ?_, ?_⟩
  · show (((r.x.val:Int):Rat)*(1/(glob.dx:Rat))).abs ≤ 2
    apply abs_scale _ _ _ hdx
    rw [← c2]; exact sp_bound _ _ hxp hxn
  · show (((r.y.val:Int):Rat)*(1/(glob.dx:Rat))).abs ≤ 2
    apply abs_scale _ _ _ hdx
    rw [← c2]; exact sp_bound _ _ hyp hyn
  · -- the height
    have u0 := boxCoord_unit 0 (Interface.srcT x) hTn
    have u1 := boxCoord_unit 1 (Interface.srcT x) hTn
    have u2 := boxCoord_unit 2 (Interface.srcT x) hTn
    have hT1' : (1:Rat) ≤ (Interface.srcT x:Rat) := hT1
    have hTpos : (0:Rat) < (Interface.srcT x:Rat) := by grind
    have ht3 : 0 ≤ 1/(Interface.srcT x:Rat) ∧ 1/(Interface.srcT x:Rat) ≤ 1 := by
      have hi := Rat.inv_pos.mpr hTpos
      refine ⟨by rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt hi, ?_⟩
      have h := Rat.mul_le_mul_of_nonneg_right hT1' (Rat.le_of_lt hi)
      rw [Rat.one_mul, Rat.mul_inv_cancel _ (Rat.ne_of_gt hTpos)] at h
      rw [Rat.div_def, Rat.one_mul]; exact h
    obtain ⟨he0, he1⟩ := reliefEpsilon_bounds (Interface.srcN x) (Interface.srcT x) (by omega)
    show ((((r.h0.val:Int):Rat)+1/(Interface.srcT x:Rat)*((r.g.val:Int):Rat)+
        boxCoord 0 (Interface.srcT x)*((r.b0.val:Int):Rat)+boxCoord 1 (Interface.srcT x)*((r.b1.val:Int):Rat)+
        boxCoord 2 (Interface.srcT x)*((r.b2.val:Int):Rat))*(1/(glob.dh:Rat))+
      ((1/(Interface.srcT x:Rat)/power 768)*reliefEpsilon (Interface.srcN x) (Interface.srcT x))*d).abs ≤ 4
    -- first part: ≤ 2
    have hsum : (((r.h0.val:Int):Rat)+1/(Interface.srcT x:Rat)*((r.g.val:Int):Rat)+
        boxCoord 0 (Interface.srcT x)*((r.b0.val:Int):Rat)+boxCoord 1 (Interface.srcT x)*((r.b1.val:Int):Rat)+
        boxCoord 2 (Interface.srcT x)*((r.b2.val:Int):Rat)).abs ≤ 2*(glob.dh:Rat) := by
      have a0 := sp_abs r.h0
      have a1 := Rat.le_trans (abs_mul_unit _ _ (abs_unit_of _ ht3.1 ht3.2)) (sp_abs r.g)
      have a2 := Rat.le_trans (abs_mul_unit _ _ (abs_unit_of _ u0.1 u0.2)) (sp_abs r.b0)
      have a3 := Rat.le_trans (abs_mul_unit _ _ (abs_unit_of _ u1.1 u1.2)) (sp_abs r.b1)
      have a4 := Rat.le_trans (abs_mul_unit _ _ (abs_unit_of _ u2.1 u2.2)) (sp_abs r.b2)
      have hhq : ((r.h0.p+r.h0.n+(r.g.p+r.g.n)+(r.b0.p+r.b0.n)+(r.b1.p+r.b1.n)+(r.b2.p+r.b2.n) : Nat) : Rat) ≤
          ((2*glob.dh : Nat) : Rat) := by exact_mod_cast hh
      push_cast at hhq
      have t1 := abs_add_le (((r.h0.val:Int):Rat)+1/(Interface.srcT x:Rat)*((r.g.val:Int):Rat)+
        boxCoord 0 (Interface.srcT x)*((r.b0.val:Int):Rat)+boxCoord 1 (Interface.srcT x)*((r.b1.val:Int):Rat))
        (boxCoord 2 (Interface.srcT x)*((r.b2.val:Int):Rat))
      have t2 := abs_add_le (((r.h0.val:Int):Rat)+1/(Interface.srcT x:Rat)*((r.g.val:Int):Rat)+
        boxCoord 0 (Interface.srcT x)*((r.b0.val:Int):Rat)) (boxCoord 1 (Interface.srcT x)*((r.b1.val:Int):Rat))
      have t3 := abs_add_le (((r.h0.val:Int):Rat)+1/(Interface.srcT x:Rat)*((r.g.val:Int):Rat))
        (boxCoord 0 (Interface.srcT x)*((r.b0.val:Int):Rat))
      have t4 := abs_add_le ((r.h0.val:Int):Rat) (1/(Interface.srcT x:Rat)*((r.g.val:Int):Rat))
      grind
    have hA := abs_scale _ _ _ hdh hsum
    -- second part: ≤ 1
    have hd7 : d ≤ 7 := by
      have h1 : ((r.dm:Nat):Rat) ≤ ((7*glob.dD : Nat):Rat) := by exact_mod_cast hdmD
      push_cast at h1
      have h2 : d*(glob.dD:Rat) ≤ 7*(glob.dD:Rat) := Rat.le_trans hdm h1
      by_cases h : d ≤ 7
      · exact h
      · have h3 : 7 < d := by grind
        have := Rat.mul_lt_mul_of_pos_right h3 hdD
        grind
    have hp768 : 1 ≤ power 768 := power_one_le 768
    have hs1 : 0 ≤ 1/(Interface.srcT x:Rat)/power 768 ∧ 1/(Interface.srcT x:Rat)/power 768 ≤ 1 := by
      have hi := Rat.inv_pos.mpr (power_pos 768)
      have hle : (power 768)⁻¹ ≤ 1 := by
        have h := Rat.mul_le_mul_of_nonneg_right hp768 (Rat.le_of_lt hi)
        rw [Rat.one_mul, Rat.mul_inv_cancel _ (Rat.ne_of_gt (power_pos 768))] at h; exact h
      rw [Rat.div_def (1/(Interface.srcT x:Rat))]
      refine ⟨Rat.mul_nonneg ht3.1 (Rat.le_of_lt hi), ?_⟩
      have := Rat.mul_le_mul_of_nonneg_right ht3.2 (Rat.le_of_lt hi)
      grind
    have he8 : reliefEpsilon (Interface.srcN x) (Interface.srcT x) ≤ 1/8 := by
      have : (1:Rat)/power 260 ≤ 1/8 := by decide +kernel
      exact Rat.le_trans he1 this
    have hB : 0 ≤ ((1/(Interface.srcT x:Rat)/power 768)*reliefEpsilon (Interface.srcN x) (Interface.srcT x))*d ∧
        ((1/(Interface.srcT x:Rat)/power 768)*reliefEpsilon (Interface.srcN x) (Interface.srcT x))*d ≤ 1 := by
      have m0 := Rat.mul_nonneg hs1.1 he0
      have m1 : (1/(Interface.srcT x:Rat)/power 768)*reliefEpsilon (Interface.srcN x) (Interface.srcT x) ≤ 1/8 := by
        have := Rat.mul_le_mul_of_nonneg_right hs1.2 he0
        grind
      refine ⟨Rat.mul_nonneg m0 hd0, ?_⟩
      have k1 := Rat.mul_le_mul_of_nonneg_right m1 hd0
      have k2 := Rat.mul_le_mul_of_nonneg_left hd7 (show (0:Rat) ≤ 1/8 by decide +kernel)
      grind
    have hBa : (((1/(Interface.srcT x:Rat)/power 768)*reliefEpsilon (Interface.srcN x) (Interface.srcT x))*d).abs ≤ 1 :=
      abs_le_of _ _ (by grind) hB.2
    have := abs_add_le ((((r.h0.val:Int):Rat)+1/(Interface.srcT x:Rat)*((r.g.val:Int):Rat)+
        boxCoord 0 (Interface.srcT x)*((r.b0.val:Int):Rat)+boxCoord 1 (Interface.srcT x)*((r.b1.val:Int):Rat)+
        boxCoord 2 (Interface.srcT x)*((r.b2.val:Int):Rat))*(1/(glob.dh:Rat)))
      (((1/(Interface.srcT x:Rat)/power 768)*reliefEpsilon (Interface.srcN x) (Interface.srcT x))*d)
    grind

/-! ## Source labels -/

theorem yorder_mem (a : SourceReferenceGradients.Sample) :
    ∀ (ps : List SourceReferenceGradients.Sample), SourceReferenceGradients.YOrder a ps →
      ∀ p, p∈ps → 0<p.1 ∧ p.1<a.1 := by
  intro ps
  induction ps generalizing a with
  | nil => intro _ p hp; cases hp
  | cons q qs ih =>
    intro h p hp
    have hq0 := SourceReferenceGradients.yorder_positive q qs h.2
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨hq0, h.1⟩
    · have := ih q h.2 p hp
      exact ⟨this.1, by have := h.1; grind⟩

/-- A sample point with `0 < y ≤ 1` and the comparison bound lies in the box. -/
theorem sample_box (p : SourceReferenceGradients.Sample) (hy0 : 0<p.1) (hy1 : p.1 ≤ 1)
    (hb : SectionE.SourceComparisonBounds.HeightBound p) : RBox (SourceReferenceGradients.samplePoint p) := by
  obtain ⟨hz0, hz1⟩ := hb
  obtain ⟨hl, hs, hcl, _, _⟩ := SectionE.SourceComparisonBounds.fixed_bounds
  have hs2 : SectionE.SourceComparisonBounds.reliefSlope ≤ 1/2 := by decide +kernel
  have hli := Rat.inv_pos.mpr hl
  have hK : (SourcePlacement.centerY-p.1)/SectionE.SourceComparisonBounds.lowerY ≤ 4 := by
    rw [Rat.div_def]
    have h1 := Rat.mul_le_mul_of_nonneg_right
      (show SourcePlacement.centerY-p.1 ≤ 4*SectionE.SourceComparisonBounds.lowerY by grind) (Rat.le_of_lt hli)
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hl), Rat.mul_one] at h1
    exact h1
  have hX : SectionE.SourceComparisonBounds.reliefSlope+SectionE.SourceComparisonBounds.reliefSlope*
      ((SourcePlacement.centerY-p.1)/SectionE.SourceComparisonBounds.lowerY) ≤ 5/2 := by
    have := Rat.mul_le_mul_of_nonneg_left hK (Rat.le_of_lt hs)
    grind
  have hz : p.2 ≤ 5/2 := by
    by_cases h0 : 0 ≤ SectionE.SourceComparisonBounds.reliefSlope+SectionE.SourceComparisonBounds.reliefSlope*
        ((SourcePlacement.centerY-p.1)/SectionE.SourceComparisonBounds.lowerY)
    · have := Rat.mul_le_mul_of_nonneg_right hy1 h0
      grind
    · have := Rat.mul_le_mul_of_nonneg_left (show SectionE.SourceComparisonBounds.reliefSlope+
        SectionE.SourceComparisonBounds.reliefSlope*
        ((SourcePlacement.centerY-p.1)/SectionE.SourceComparisonBounds.lowerY) ≤ 0 by grind) (Rat.le_of_lt hy0)
      grind
  refine ⟨?_, ?_, ?_⟩
  · show ((1:Rat)/2).abs ≤ 2; decide +kernel
  · show p.1.abs ≤ 2; exact abs_le_of _ _ (by grind) (by grind)
  · show p.2.abs ≤ 4; exact abs_le_of _ _ (by grind) (by grind)

/-- **Box at the source labels.** -/
theorem source_box (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o)
    (i : Nat) (hi : i<Con.nOf o) : RBox (Con.refPoint o (285+i)) := by
  rw [Fib.SPos.refPoint_source H x src hx o hr i hi]
  obtain ⟨_, _, _, _, hN, _, hs, hT, _⟩ := Con.source_link x src hx _ _ o hr
  have hlen : (Fib.SPos.srcHts H x o).length=Con.nOf o := SourceConstructor.sourceHeights_length _ _ _ _
  have hi' : i<(Fib.SPos.srcHts H x o).length := by rw [hlen]; exact hi
  have hmem : (Fib.SPos.srcHts H x o).getD i (0,0)∈Fib.SPos.srcHts H x o := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]; exact List.getElem_mem hi'
  have hord := SourceRootedFan.actual_heights_order o.compiled.target
    (SectionB.FiniteSchedule.compressionBits (H x)) o.compiled.weights hN hT
    (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length
      (SectionB.FiniteSchedule.compressionBits (H x)))
  have hy := yorder_mem _ _ hord _ hmem
  have hhb := SectionE.SourceComparisonBounds.actual_height_bound o.compiled.target
    (SectionB.FiniteSchedule.compressionBits (H x))
    (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length
      (SectionB.FiniteSchedule.compressionBits (H x))) o.compiled.weights hN hT hs _ hmem
  have hroot : SourcePlacement.rootY ≤ 1 := SourceTargetBounds.rootY_upper
  exact sample_box _ hy.1 (by have := hy.2; grind) hhb

/-! ## Every label -/

/-- **The reference box at every label.** -/
theorem refPoint_box (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o)
    (v : Nat) : RBox (Con.refPoint o v) := by
  obtain ⟨_, _, hNe, _, _, _, _, _, _⟩ := Con.source_link x src hx _ _ o hr
  have hn : Con.nOf o=Interface.srcN x := hNe
  by_cases h1 : 901+Interface.srcN x ≤ v
  · rw [Con.RefSem.refPoint_outside x src hx _ _ o hr v h1]
    refine ⟨?_, ?_, ?_⟩ <;> (show (0:Rat).abs ≤ _; decide +kernel)
  by_cases h2 : 285 ≤ v ∧ v<285+Interface.srcN x
  · have e : v=285+(v-285) := by omega
    rw [e]; exact source_box H x src hx o hr _ (by omega)
  · obtain ⟨j, hj, rfl⟩ := Con.RefSem.notSrc_shift (Interface.srcN x) v (by omega) (by omega)
    exact fixed_box H x src hx o hr j hj

theorem abs_diff_le (a b : Rat) (M : Rat) (ha : a.abs ≤ M) (hb : b.abs ≤ M) : (b-a).abs ≤ 2*M := by
  have := abs_sub_le b a; grind

/-- **Box of every facet of CON's reference** (so `P = 16` with room to spare). -/
theorem facet_box (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o)
    (f : LiteralStellarBirth.EFacet) (hf : f∈o.facets) :
    n1 (faceU (f.value 0)) ≤ 8 ∧ n1 (faceV (f.value 0)) ≤ 8 ∧ (faceA (f.value 0)).abs ≤ 8 ∧
      (faceB (f.value 0)).abs ≤ 8 := by
  obtain ⟨a, b, c, _, _, _, ha, hb, hc⟩ := facet_corners_ref H x src hx o hr f hf
  obtain ⟨ax, ay, az⟩ := refPoint_box H x src hx o hr a
  obtain ⟨bx, bY, bz⟩ := refPoint_box H x src hx o hr b
  obtain ⟨cx, cy, cz⟩ := refPoint_box H x src hx o hr c
  unfold faceU faceV faceA faceB n1
  rw [ha, hb, hc]
  have h1 := abs_diff_le _ _ _ ax bx
  have h2 := abs_diff_le _ _ _ ay bY
  have h3 := abs_diff_le _ _ _ ax cx
  have h4 := abs_diff_le _ _ _ ay cy
  have h5 := abs_diff_le _ _ _ az bz
  have h6 := abs_diff_le _ _ _ az cz
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem facet_box16 (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o)
    (f : LiteralStellarBirth.EFacet) (hf : f∈o.facets) :
    n1 (faceU (f.value 0)) ≤ 16 ∧ n1 (faceV (f.value 0)) ≤ 16 ∧ (faceA (f.value 0)).abs ≤ 16 ∧
      (faceB (f.value 0)).abs ≤ 16 := by
  obtain ⟨h1, h2, h3, h4⟩ := facet_box H x src hx o hr f hf
  exact ⟨by grind, by grind, by grind, by grind⟩

end ConvexUnfolding.SectionI.TheoremT
