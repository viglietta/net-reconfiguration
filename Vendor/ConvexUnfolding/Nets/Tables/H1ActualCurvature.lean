module

public import ConvexUnfolding.Nets.Tables.H1AffineCurvature
public import ConvexUnfolding.Nets.Tables.H1ProfileCurvature
public import ConvexUnfolding.Nets.Tables.H1GuardHeight
public import ConvexUnfolding.Nets.TheoremT.TableGeometry
public import ConvexUnfolding.Nets.Heights.WordPrograms

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The actual reference coordinates and selected heights on one guard. Its
curvature is computed in the literal template face order; a reversed face
cycle must reverse this signed result when identifying geometric holonomy.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionH.FixedSupport.Cert (glob)
open ConvexUnfolding.SectionI.H1Cert (guardSpec templateFaces)
open ConvexUnfolding.SectionC.FixedGuardData (guardVertex)
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)

def h1GuardOrigin (j : Nat) : Q2 := fpPt (guardSpec j).corners.1

def h1GuardU (j : Nat) : Q2 := sub2 (fpPt (guardSpec j).corners.2.1) (h1GuardOrigin j)

def h1GuardV (j : Nat) : Q2 := sub2 (fpPt (guardSpec j).corners.2.2) (h1GuardOrigin j)

set_option maxRecDepth 20000 in
theorem h1GuardDetChecks :
    (List.range 13).all (fun j => decide (det2 (h1GuardU j) (h1GuardV j) ≠ 0))=true := by decide +kernel

theorem h1_footprint_image (j z : Nat) (hj : j < 13) (hz : z < 71) :
    fpPt (guardVertex (guardSpec j) z) =
      h1Image (h1GuardOrigin j) (h1GuardU j) (h1GuardV j) (h1TemplatePoint z) := by
  obtain ⟨hx,hy,_⟩ := h1_guard_table_facts j z hj hz
  have hd : (h1XYDen : Rat) ≠ 0 := by decide +kernel
  have ix := h1_affine_decode h1XYDen glob.dx (h1TemplateRow z).1 (h1TemplateRow z).2.1 _ _ _ _ hd hx
  have iy := h1_affine_decode h1XYDen glob.dx (h1TemplateRow z).1 (h1TemplateRow z).2.1 _ _ _ _ hd hy
  change (fpX (guardVertex (guardSpec j) z) : Rat)/(glob.dx : Rat) = _ at ix
  change (fpY (guardVertex (guardSpec j) z) : Rat)/(glob.dx : Rat) = _ at iy
  apply Prod.ext
  · change (fpX (guardVertex (guardSpec j) z) : Rat)/(glob.dx : Rat) = _
    rw [ix]
    simp only [h1Image,h1GuardOrigin,h1GuardU,h1GuardV,h1Linear,h1TemplatePoint,
      add2,sub2,fpPt,fpX,heightRecord,vdflt,zeroHeightRecord]
    grind
  · change (fpY (guardVertex (guardSpec j) z) : Rat)/(glob.dx : Rat) = _
    rw [iy]
    simp only [h1Image,h1GuardOrigin,h1GuardU,h1GuardV,h1Linear,h1TemplatePoint,
      add2,sub2,fpPt,fpY,heightRecord,vdflt,zeroHeightRecord]
    grind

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
    have de : d w=(hh w hw).choose := dif_pos hw
    by_cases hj : j<2
    · rw [if_pos hj,de,Rat.abs_of_nonneg (Rat.mul_nonneg he hd.1)]
      have hh' := Rat.mul_le_mul_of_nonneg_left hd.2.1 he
      grind only
    · rw [if_neg hj,Rat.abs_zero]
      decide +kernel
  · intro w hw
    dsimp only
    obtain ⟨_,_,hi,hval⟩ := (hh w hw).choose_spec
    rw [hval]
    have de : d w=(hh w hw).choose := dif_pos hw
    by_cases hj : j<2
    · rw [if_pos hj,de]
      generalize (hh w hw).choose = val
      rw [hscale hj]
      simp only [h1GuardSign,if_pos (show j<4 by omega),Rat.intCast_one]
      grind only
    · rw [if_neg hj,hi (by omega)]
      grind only

theorem h1_guard_profile (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : Output) (ho : Con.reference H x=some o)
    (j : Nat) (hj : j < 13) :
    ∃ E : Nat → Rat, (∀ w, w < 71 → (E w).abs ≤ 1/(2:Rat)^2048) ∧
      ∀ w, w < 71 → refH o (sourceShift (srcN x) (guardVertex (guardSpec j) w)) =
        h1MacroBase j w + ((h1GuardSign j : Rat)*h1GuardRho j (inputParameters x))*
          (h1TemplateHeight w + E w) := by
  let eps := ReliefSelection.reliefEpsilon (srcN x) (srcT x)
  obtain ⟨he0,he7⟩ := h1_eps_small (srcN x) (srcT x) (ReliefSelection.Programs.srcT_pos hx)
  exact h1_profile_assemble j (inputParameters x) h1TemplateHeight (h1MacroBase j) _ eps
    (inputProfileScale x) he0 he7 (fun h => by
      simp [h1GuardRho,h1GuardPower,show j<4 by omega,inputParameters,inputProfileScale,Con.boxPoint,eps])
    (fun w hw => h1_guard_actual_height H x src hx o ho j w hj hw)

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

/-- For the *actual* selected heights, the same normalized curvature enclosure
holds independently of the input. The orientation is the archived template order. -/
theorem h1_actual_guard_curvature (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : Output) (ho : Con.reference H x=some o)
    (j z : Nat) (hj : j<13) (hl : 3≤z) (hu : z<71) :
    let label := fun w => sourceShift (srcN x) (guardVertex (guardSpec j) w)
    let r := (h1GuardSign j : Rat)*h1GuardRho j (inputParameters x)
    ∃ k : Rat, h1CurvLower z ≤ k ∧ k ≤ h1CurvUpper z ∧
      starCurv (fun w => refP o (label w)) (h1Star z) (fun w => refH o (label w)) =
        (det2 (h1GuardU j) (h1GuardV j))⁻¹*(r*r*k) := by
  intro label r
  let b (w : Nat) : Rat := (heightRecord w).h0.val/(glob.dh : Rat)
  let c := (guardSpec j).corners
  let g : Q2 := (b c.2.1-b c.1,b c.2.2-b c.1)
  obtain ⟨E,hE,hH⟩ := h1_guard_profile H x src hx o ho j hj
  let K := fun w => h1TemplateHeight w+E w
  refine ⟨starCurv h1TemplatePoint (h1Star z) K, (h1_perturbed_template_curvature z hl hu E hE).1,
    (h1_perturbed_template_curvature z hl hu E hE).2, ?_⟩
  have hP := TheoremT.actual_footprint H x src hx o ho
  have hpt (w : Nat) (hw : w < 71) : refP o (label w) =
      h1Image (h1GuardOrigin j) (h1GuardU j) (h1GuardV j) (h1TemplatePoint w) := by
    exact (hP _ (h1_guard_vertex_lt j w hj hw)).trans (h1_footprint_image j w hj hw)
  have hht (w : Nat) (hw : w < 71) : refH o (label w) =
      (b c.1+dot2 g (h1TemplatePoint w)) + r*K w := by
    rw [hH _ hw]
    have he : h1MacroBase j w = b c.1+dot2 g (h1TemplatePoint w) := by
      simp only [h1MacroBase,h1Affine,b,c,g,dot2]
      grind
    rw [he]
  rw [h1_star_local_congr z hl hu _ _ _ _ hpt hht]
  apply h1_guard_affine_curvature
  · exact of_decide_eq_true (List.all_eq_true.mp h1GuardDetChecks j (List.mem_range.mpr hj))
  · intro f hf
    have hb := List.all_eq_true.mp h1FaceBudgets f ((h1_star_geometry z hl hu).1 f hf)
    simp only [h1FaceBudget,Bool.and_eq_true,decide_eq_true_eq] at hb
    exact Rat.ne_of_gt hb.1.1.2

end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_actual_guard_curvature
