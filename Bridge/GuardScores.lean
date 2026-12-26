import ConvexUnfolding.Nets.Tables.H1PhysicalScores
import ConvexUnfolding.Nets.Tables.H1EdgeReserve

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Disk
open ConvexUnfolding
open ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionH.FixedSupport.Cert (glob vtab)
open ConvexUnfolding.SectionC.FixedGuardData (guardVertex)
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.CircuitBounds

structure Profile (j : Nat) (p : Nat → Q2) (h : Nat → Rat) (r : Rat) : Prop where
  guard : j < 13
  positive : 0 < r*r
  position : ∀ w, w < 71 →
    p w = h1Image (h1GuardOrigin j) (h1GuardU j) (h1GuardV j) (h1TemplatePoint w)
  height : ∃ E : Nat → Rat, (∀ w, w < 71 → (E w).abs ≤ 1/(2:Rat)^2048) ∧
    ∀ w, w < 71 → h w = h1MacroBase j w + r*(h1TemplateHeight w + E w)

def kappa (j : Nat) (p : Nat → Q2) (h : Nat → Rat) (z : Nat) : Rat :=
  let d := det2 (h1GuardU j) (h1GuardV j)
  (d/d.abs)*starCurv p (h1Star z) h

private theorem h1_eps_small (N T : Nat) (hT : 1 ≤ T) :
    0 ≤ ReliefSelection.reliefEpsilon N T ∧
    7*ReliefSelection.reliefEpsilon N T ≤ 1/(2:Rat)^2048 := by
  have hf : 1 ≤ (N+1)^4*T^4 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hT)
  have hq : (1 : Rat) ≤ (((N+1)^4*T^4 : Nat) : Rat) := by exact_mod_cast hf
  have h := Rat.mul_le_mul_of_nonneg_left hq (power_nonneg 100000)
  have hb := positive_inverse_bound _ _ (power_pos 100000) (by simpa only [Rat.mul_one] using h)
  have hpos := (ReliefSelection.reliefEpsilon_bounds N T hT).1
  have hb' : ReliefSelection.reliefEpsilon N T ≤ 1/power 100000 := hb.2
  have hn : (7 : Rat)*(1/power 100000) ≤ 1/2^2048 := by decide +kernel
  exact ⟨hpos,by grind only⟩

private theorem h1_profile_assemble (j : Nat) (t : Nat → Rat) (tr base h : Nat → Rat)
    (eps b : Rat) (he : 0≤eps) (he7 : 7*eps≤1/(2:Rat)^2048)
    (hscale : j<2 → b=h1GuardRho j t*eps)
    (hh : ∀ w, w<71 → ∃ d : Rat, 0≤d ∧ d≤7 ∧ (2≤j → d=0) ∧
      h w=base w+(h1GuardSign j:Rat)*h1GuardRho j t*tr w+b*d) :
    ∃ E : Nat → Rat, (∀ w, w<71 → (E w).abs≤1/(2:Rat)^2048) ∧
      ∀ w, w<71 → h w=base w+((h1GuardSign j:Rat)*h1GuardRho j t)*(tr w+E w) := by
  classical
  let d := fun w => if hw : w<71 then (hh w hw).choose else 0
  refine ⟨fun w => if j<2 then eps*d w else 0,?_,?_⟩
  · intro w hw
    dsimp only
    have hd := (hh w hw).choose_spec
    have de : d w=(hh w hw).choose := dite_eq_left hw
    by_cases hj : j<2
    · rw [ite_eq_left hj,de,Rat.abs_of_nonneg (Rat.mul_nonneg he hd.1)]
      have hh' := Rat.mul_le_mul_of_nonneg_left hd.2.1 he
      grind only
    · rw [ite_eq_right hj,Rat.abs_zero]
      decide +kernel
  · intro w hw
    dsimp only
    obtain ⟨_,_,hi,hval⟩ := (hh w hw).choose_spec
    rw [hval]
    have de : d w=(hh w hw).choose := dite_eq_left hw
    by_cases hj : j<2
    · rw [ite_eq_left hj,de]
      generalize (hh w hw).choose = val
      rw [hscale hj]
      simp only [h1GuardSign,ite_eq_left (show j<4 by omega),Rat.intCast_one]
      grind only
    · rw [ite_eq_right hj,hi (by omega)]
      grind only

theorem profile_of_records (j N T : Nat) (t : Nat → Rat)
    (p : Nat → Q2) (h : Nat → Rat) (hj : j < 13)
    (hT : 1 ≤ T) (ht : t 3 = 1/(T:Rat))
    (positions : ∀ w, w < 71 → p w = fpPt (guardVertex (guardSpec j) w))
    (heights : ∀ w, w < 71 → ∃ d : Rat, 0 ≤ d ∧ d ≤ 7 ∧ (2 ≤ j → d = 0) ∧
      h w = recordBaseHeight glob (heightRecord (guardVertex (guardSpec j) w)) t +
        ReliefSelection.upperRelief T * ReliefSelection.reliefEpsilon N T * d) :
    Profile j p h ((h1GuardSign j : Rat) * h1GuardRho j t) := by
  refine ⟨hj, ?_, fun w hw => (positions w hw).trans (h1_footprint_image j w hj hw), ?_⟩
  · have hT' : (0 : Rat) < (T:Rat) := Rat.natCast_pos.mpr hT
    have hρ : 0 < h1GuardRho j t := by
      simp only [h1GuardRho, ht, Rat.div_def, Rat.one_mul]
      exact Rat.mul_pos (Rat.inv_pos.mpr hT') (Rat.inv_pos.mpr (power_pos _))
    have hs := Rat.mul_pos hρ hρ
    by_cases hj4 : j < 4
    · simpa only [h1GuardSign, ite_eq_left hj4, Rat.intCast_one, Rat.one_mul] using hs
    · simp only [h1GuardSign, ite_eq_right hj4, Rat.intCast_neg, Rat.intCast_one]
      grind only
  · obtain ⟨h0, h7⟩ := h1_eps_small N T hT
    refine h1_profile_assemble j t h1TemplateHeight (h1MacroBase j) h (ReliefSelection.reliefEpsilon N T)
      (ReliefSelection.upperRelief T * ReliefSelection.reliefEpsilon N T) h0 h7 ?_ ?_
    · intro hj2
      simp only [ReliefSelection.upperRelief, h1GuardRho, ht, h1GuardPower,
        ite_eq_left (show j < 4 by omega), Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]
    · intro w hw
      obtain ⟨d, hd0, hd7, hz, eq⟩ := heights w hw
      rw [h1_guard_base_height j w hj hw t] at eq
      exact ⟨d, hd0, hd7, hz, eq⟩

theorem profile_of_vtab (j N T : Nat) (t : Nat → Rat)
    (p : Nat → Q2) (h : Nat → Rat) (hj : j < 13)
    (hT : 1 ≤ T) (ht : t 3 = 1/(T:Rat))
    (positions : ∀ w, w < 71 → p w = fpPt (guardVertex (guardSpec j) w))
    (heights : ∀ w, w < 71 → ∃ (v : VRec) (d : Rat),
      vtab[guardVertex (guardSpec j) w]? = some v ∧ DOk glob v d ∧
      h w = (v.pt glob (t 3) (t 0) (t 1) (t 2) (ReliefSelection.reliefEpsilon N T) d).z) :
    Profile j p h ((h1GuardSign j : Rat) * h1GuardRho j t) := by
  refine profile_of_records j N T t p h hj hT ht positions ?_
  intro z hz
  obtain ⟨r, d, hr, hd, hp⟩ := heights z hz
  have hrec : heightRecord (guardVertex (guardSpec j) z)=r := by
    simp only [heightRecord,List.getD_eq_getElem?_getD,hr,Option.getD_some]
  have hdm := PropW.vtab_dm_le _ r hr
  have hdm' : (r.dm:Rat)≤7*(glob.dD:Rat) := by exact_mod_cast hdm
  have hD : (glob.dD:Rat)=65536 := rfl
  have hd7 : d≤7 := by
    have hh := hd.2
    rw [hD] at hh hdm'
    grind
  have hdz : 2≤j → d=0 := by
    intro ha
    have hm := h1_guard_inactive_dm j z hj hz ha
    rw [hrec] at hm
    have hh := hd.2
    rw [hD,hm] at hh
    have hd0 := hd.1
    change d*65536≤0 at hh
    grind
  refine ⟨d,hd.1,hd7,hdz,?_⟩
  rw [hp, recordHeight_perturb, ← hrec, ht]
  simp only [ReliefSelection.upperRelief, Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]

variable {j : Nat} {p : Nat → Q2} {h : Nat → Rat} {r : Rat}

private theorem h1_star_local_congr (z : Nat) (hl : 3 ≤ z) (hu : z < 71)
    (P Q : Nat → Q2) (H K : Nat → Rat)
    (hp : ∀ w, w<71 → P w=Q w) (hh : ∀ w, w<71 → H w=K w) :
    starCurv P (h1Star z) H = starCurv Q (h1Star z) K := by
  have eqg (f) (hf : f ∈ h1Star z) : gradient P H f = gradient Q K f := by
    have hb := List.all_eq_true.mp h1FaceBudgets f ((h1_star_geometry z hl hu).1 f hf)
    simp only [h1FaceBudget,Bool.and_eq_true,decide_eq_true_eq] at hb
    obtain ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hb
    simp only [gradient,hp _ ha,hp _ hb,hp _ hc,hh _ ha,hh _ hb,hh _ hc]
  unfold starCurv curvB
  congr 2
  apply List.map_congr_left
  intro fg hfg
  obtain ⟨h1,h2⟩ := mem_cycPairs _ _ hfg
  rw [eqg _ h1, eqg _ h2]

private theorem Profile.normalized (prof : Profile j p h r) :
    ∃ K : Nat → Rat, (∀ z, 3 ≤ z → z < 71 → h1CurvLower z ≤ K z ∧ K z ≤ h1CurvUpper z) ∧
      ∀ z, 3 ≤ z → z < 71 → starCurv p (h1Star z) h =
        (det2 (h1GuardU j) (h1GuardV j))⁻¹ * (r*r*K z) := by
  have hj := prof.guard
  obtain ⟨E,hE,hH⟩ := prof.height
  let K := fun w => h1TemplateHeight w + E w
  refine ⟨fun z => starCurv h1TemplatePoint (h1Star z) K,
    fun z hl hu => h1_perturbed_template_curvature z hl hu E hE, ?_⟩
  intro z hl hu
  let b (w : Nat) : Rat := (heightRecord w).h0.val/(glob.dh : Rat)
  let c := (guardSpec j).corners
  let g : Q2 := (b c.2.1-b c.1,b c.2.2-b c.1)
  have hht (w : Nat) (hw : w < 71) : h w =
      (b c.1+dot2 g (h1TemplatePoint w)) + r*K w := by
    rw [hH _ hw]
    have he : h1MacroBase j w = b c.1+dot2 g (h1TemplatePoint w) := by
      simp only [h1MacroBase,h1Affine,b,c,g,dot2]
      grind
    rw [he]
  rw [h1_star_local_congr z hl hu _ _ _ _ prof.position hht]
  apply h1_guard_affine_curvature
  · exact of_decide_eq_true (List.all_eq_true.mp h1GuardDetChecks j (List.mem_range.mpr hj))
  · intro f hf
    have hb := List.all_eq_true.mp h1FaceBudgets f ((h1_star_geometry z hl hu).1 f hf)
    simp only [h1FaceBudget,Bool.and_eq_true,decide_eq_true_eq] at hb
    exact Rat.ne_of_gt hb.1.1.2

theorem Profile.bound (prof : Profile j p h r) (z : Nat) (hz : IsHelper z) :
    0 ≤ kappa j p h z ∧ kappa j p h z ≤ 64*(r*r) := by
  have hj := prof.guard
  obtain ⟨K, interval, relation⟩ := prof.normalized
  have hk := relation z hz.1 hz.2
  obtain ⟨hlo, hhi⟩ := interval z hz.1 hz.2
  let d := det2 (h1GuardU j) (h1GuardV j)
  have h0 := List.all_eq_true.mp h1_unit_curv_bounds z (List.mem_range'_1.mpr ⟨hz.1,hz.2⟩)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h0
  have hdet : 1/4≤d.abs := of_decide_eq_true
    (List.all_eq_true.mp h1_guard_det_lower j (List.mem_range.mpr hj))
  have hd : d≠0 := of_decide_eq_true (List.all_eq_true.mp h1GuardDetChecks j (List.mem_range.mpr hj))
  have habs : 0<d.abs := by grind only
  have hinv := Rat.mul_inv_cancel _ hd
  have heq : kappa j p h z = (r*r*K z)/d.abs := by
    change (d/d.abs)*starCurv p (h1Star z) h = _
    rw [hk]
    simp only [Rat.div_def]
    grind
  rw [heq]
  have hr : 0≤r*r := Rat.le_of_lt prof.positive
  have ha := Rat.le_trans h0.1 hlo
  have hb := Rat.le_trans hhi h0.2
  have hnonneg := Rat.mul_nonneg (Rat.mul_nonneg hr ha) (Rat.le_of_lt (Rat.inv_pos.mpr habs))
  refine ⟨by simpa only [Rat.div_def] using hnonneg,?_⟩
  apply Rat.le_of_mul_le_mul_right _ habs
  rw [Rat.div_mul_cancel (Rat.ne_of_gt habs)]
  have ha' := Rat.mul_le_mul_of_nonneg_left hb hr
  have hd' := Rat.mul_le_mul_of_nonneg_left hdet (Rat.mul_nonneg (by decide : (0:Rat)≤64) hr)
  grind

private theorem h1_gram_dot (u v e w : Q2) (m : H1Gram) (d : Rat)
    (h1 : dot2 u u * (m.den : Rat) = d * (m.xx : Rat))
    (h2 : dot2 u v * (m.den : Rat) = d * (m.xy : Rat))
    (h3 : dot2 v v * (m.den : Rat) = d * (m.yy : Rat)) :
    dot2 (h1Linear u v e) (h1Linear u v w) * (m.den : Rat) =
      d*((m.xx*e.1+m.xy*e.2)*w.1 + (m.xy*e.1+m.yy*e.2)*w.2) := by
  calc
    _ = (dot2 u u*(m.den:Rat))*(e.1*w.1) +
      (dot2 u v*(m.den:Rat))*(e.1*w.2+e.2*w.1) +
      (dot2 v v*(m.den:Rat))*(e.2*w.2) := by simp only [h1Linear,dot2]; grind
    _ = _ := by rw [h1,h2,h3]; grind

private theorem h1_num_diff (x y : Nat) :
    (sub2 (h1TemplatePoint y) (h1TemplatePoint x)).1 * (h1XYDen : Rat) =
      ((h1TemplateRow y).1 : Rat) - ((h1TemplateRow x).1 : Rat) ∧
    (sub2 (h1TemplatePoint y) (h1TemplatePoint x)).2 * (h1XYDen : Rat) =
      ((h1TemplateRow y).2.1 : Rat) - ((h1TemplateRow x).2.1 : Rat) := by
  have hn : (h1XYDen : Rat) ≠ 0 := by decide +kernel
  have hi := Rat.mul_inv_cancel _ hn
  simp only [h1TemplatePoint,sub2,Rat.div_def]
  grind

private theorem Profile.projection (prof : Profile j p h r) (x y z : Nat) (sgn : Int)
    (hx : x < 71) (hy : y < 71) (hz : z < 71) :
    let m := h1GramAt j
    ((sgn : Rat)*dot2 (sub2 (p y) (p x)) (sub2 (p x) (p z)))*
        ((m.den : Rat)*(h1XYDen : Rat)*(h1XYDen : Rat)) =
      (det2 (h1GuardU j) (h1GuardV j)).abs * (h1DotNumerator m x y z sgn : Rat) := by
  intro m
  have hj := prof.guard
  let u := h1GuardU j
  let v := h1GuardV j
  let d := (det2 u v).abs
  let e := sub2 (h1TemplatePoint y) (h1TemplatePoint x)
  let w := sub2 (h1TemplatePoint x) (h1TemplatePoint z)
  let D : Rat := h1XYDen
  have he := prof.position
  rw [he y hy, he x hx, he z hz, h1_image_sub, h1_image_sub]
  have hG := List.all_eq_true.mp h1PhysicalGramChecks j (List.mem_range.mpr hj)
  simp only [h1PhysicalGramCheck,Bool.and_eq_true,decide_eq_true_eq] at hG
  have hd := h1_gram_dot u v e w m d hG.1.1.2 hG.1.2 hG.2
  change ((sgn : Rat)*dot2 (h1Linear u v e) (h1Linear u v w)) * ((m.den : Rat)*D*D) = _
  calc
    _ = (sgn : Rat)*(dot2 (h1Linear u v e) (h1Linear u v w)*(m.den : Rat))*D*D := by grind
    _ = d*(sgn : Rat)*(((m.xx:Rat)*(e.1*D)+(m.xy:Rat)*(e.2*D))*(w.1*D) +
        ((m.xy:Rat)*(e.1*D)+(m.yy:Rat)*(e.2*D))*(w.2*D)) := by rw [hd]; grind
    _ = _ := by
      rw [(h1_num_diff x y).1,(h1_num_diff x y).2,(h1_num_diff z x).1,(h1_num_diff z x).2]
      simp only [h1DotNumerator,Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub]
      grind

private theorem h1_sum_right (zs : List Nat) (f : Nat → Rat) (t : Rat) :
    (zs.map f).sum*t = (zs.map (fun z => f z*t)).sum := by
  induction zs with
  | nil => simp [Rat.zero_mul]
  | cons z zs ih => simp only [List.map_cons,List.sum_cons,Rat.add_mul,ih]

private theorem h1_normalize_score (p : Nat → Q2) (k K : Nat → Rat) (r d : Rat) (m : H1Gram)
    (x y : Nat) (sgn : Int) (sel : Nat → Prop) (hd : d≠0)
    (hk : ∀ z, 3≤z → z<71 → k z=d⁻¹*(r*r*K z))
    (hp : ∀ z, 3≤z → z<71 →
      ((sgn : Rat)*dot2 (sub2 (p y) (p x)) (sub2 (p x) (p z)))*
          ((m.den : Rat)*(h1XYDen : Rat)*(h1XYDen : Rat)) =
        d.abs*(h1DotNumerator m x y z sgn : Rat)) :
    h1PhysicalScore p (fun z => (d/d.abs)*k z) x y sgn sel *
        (((m.den : Rat)*(h1XYDen : Rat)*(h1XYDen : Rat))*(h1CurvDen : Rat)) =
      h1SelectedRow K m x y sgn sel * (r*r) := by
  classical
  unfold h1PhysicalScore h1SelectedRow
  rw [h1_sum_right,h1_sum_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  obtain ⟨hl,hu⟩ := List.mem_range'_1.mp hz
  by_cases hs : sel z
  · simp only [ite_eq_left hs,hk z hl hu]
    have hinv := Rat.mul_inv_cancel _ hd
    have hab : d.abs ≠ 0 := fun he => hd (Rat.abs_eq_zero_iff.mp he)
    have hia := Rat.mul_inv_cancel _ hab
    have h := hp z hl hu
    generalize ((sgn : Rat)*dot2 (sub2 (p y) (p x)) (sub2 (p x) (p z))) = t at h ⊢
    generalize ((m.den : Rat)*(h1XYDen : Rat)*(h1XYDen : Rat)) = f at h ⊢
    simp only [Rat.div_def]
    calc
      _ = (d*d⁻¹)*d.abs⁻¹*(r*r)*(K z)*(t*f)*(h1CurvDen : Rat) := by grind
      _ = _ := by rw [hinv,h]; grind
  · simp only [ite_eq_right hs,Rat.zero_mul]

private theorem h1_physical_bound (s row r d : Rat) (den : Int) (hden : 0 < den)
    (hr : 0 < r*r) (hd : d=((den:Rat)*(h1XYDen : Rat)*(h1XYDen : Rat))*(h1CurvDen : Rat))
    (hs : s*d = row*(r*r)) (hrow : row < ((-(den*2^925) : Int) : Rat)) :
    s < -(r*r)/(2:Rat)^435 := by
  subst d
  have hden' : (0:Rat)<(den:Rat) := by exact_mod_cast hden
  have hXY : (0:Rat)<(h1XYDen:Rat) := by decide +kernel
  have hC : (0:Rat)<(h1CurvDen:Rat) := by decide +kernel
  have hscale := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hden' hXY) hXY) hC
  have hnum : (-(1:Rat)/(2:Rat)^435)*((h1XYDen:Rat)*(h1XYDen:Rat)*(h1CurvDen:Rat)) =
      -((2^925:Int):Rat) := by decide +kernel
  have he : (-(r*r)/(2:Rat)^435)*(((den:Rat)*(h1XYDen:Rat)*(h1XYDen:Rat))*(h1CurvDen:Rat)) =
      ((-(den*2^925):Int):Rat)*(r*r) := by
    simp only [Rat.intCast_neg,Rat.intCast_mul,Rat.div_def] at hnum ⊢
    calc
      _ = (r*r)*(den:Rat)*(-(1:Rat)*((2:Rat)^435)⁻¹*((h1XYDen:Rat)*(h1XYDen:Rat)*(h1CurvDen:Rat))) := by grind
      _ = _ := by rw [hnum]; grind
  have hh := (Rat.mul_lt_mul_right hr).mpr hrow
  apply (Rat.mul_lt_mul_right hscale).mp
  rw [hs,he]
  exact hh

theorem Profile.scores (prof : Profile j p h r) :
    let k := kappa j p h
    (∀ par t, t ∈ edgeTags → EdgeFires par t →
      h1PhysicalScore p k t.1 t.2.1 1 (Anc par t.1) < -(r*r)/(2:Rat)^435) ∧
    (∀ par t, t ∈ hubTags → HubFires par t →
      let sign : Int := if t.1 == 1 then -1 else 1
      h1PhysicalScore p k 3 4 sign (Sec par t.1) < -(r*r)/(2:Rat)^435 ∧
      h1PhysicalScore p k 3 14 sign (Sec par t.1) < -(r*r)/(2:Rat)^435) := by
  intro k
  have hj := prof.guard
  let d := det2 (h1GuardU j) (h1GuardV j)
  obtain ⟨K,hbound,hk⟩ := prof.normalized
  have he := h1_fired_edge_margin K hbound j hj
  have hh := h1_fired_hub_margins K hbound j hj
  have hd := of_decide_eq_true (List.all_eq_true.mp h1GuardDetChecks j (List.mem_range.mpr hj))
  have hG := List.all_eq_true.mp h1PhysicalGramChecks j (List.mem_range.mpr hj)
  simp only [h1PhysicalGramCheck,Bool.and_eq_true,decide_eq_true_eq] at hG
  have bound (x y : Nat) (hx : x<71) (hy : y<71) (sgn : Int) (sel : Nat → Prop)
      (hb : h1SelectedRow K (h1GramAt j) x y sgn sel < ((-((h1GramAt j).den*2^925):Int):Rat)) :
      h1PhysicalScore p k x y sgn sel < -(r*r)/(2:Rat)^435 := by
    apply h1_physical_bound _ _ _ _ _ hG.1.1.1.1 prof.positive rfl _ hb
    exact h1_normalize_score p _ K r d _ x y sgn sel hd hk
      (fun z _ hz => prof.projection x y z sgn hx hy hz)
  constructor
  · intro par t ht hf
    have all : edgeTags.all (fun t => decide (t.1<71) && decide (t.2.1<71))=true := by decide +kernel
    have hb := List.all_eq_true.mp all t ht
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
    exact bound _ _ hb.1 hb.2 _ _ (he par t ht hf)
  · intro par t ht hf sign
    exact ⟨bound 3 4 (by decide) (by decide) sign _ (hh par t ht hf).1,
      bound 3 14 (by decide) (by decide) sign _ (hh par t ht hf).2⟩

end Bridge.Disk
