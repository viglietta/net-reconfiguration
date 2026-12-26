module

public import ConvexUnfolding.Nets.Canonical.RowMargin
public import ConvexUnfolding.Nets.Tables.HeightActual
public import ConvexUnfolding.Nets.TheoremT.RefBox

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The actual selected relief is smaller than every canonical row margin

The input-dependent factor T^4 in reliefEpsilon is retained. In particular
an error bounded by 2^60000 times the corner-height remainder is strictly
smaller than the inherited 2^-1997/T^2 contact margin for every valid input.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.Perturb

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.ReliefSelection
open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionI.Interface (W srcN srcT)

def heightError (N T : Nat) : Rat :=
  7*((1/(T:Rat))/power 768)*reliefEpsilon N T

theorem upper_factor_unit (T : Nat) (hT : 1≤T) :
    0≤(1/(T:Rat))/power 768 ∧ (1/(T:Rat))/power 768≤1 := by
  have ht : (1:Rat)≤(T:Rat) := by exact_mod_cast hT
  have hd : 1≤(T:Rat)*power 768 := by
    have hm := Rat.mul_le_mul_of_nonneg_right ht (power_nonneg 768)
    have ho := power_one_le 768
    grind
  have hi := positive_inverse_bound ((T:Rat)*power 768) 1 (by decide) hd
  have hp := inverse_positive ((T:Rat)*power 768) (by grind)
  have he : (1/(T:Rat))/power 768=1/((T:Rat)*power 768) := by
    simp only [Rat.div_def,Rat.inv_mul_rev]
    grind
  rw [he]
  exact ⟨Rat.le_of_lt hp,by simpa only [show (1:Rat)/1=1 by decide +kernel] using hi.2⟩

theorem reliefEpsilon_square_bound (N T : Nat) (hT : 1≤T) :
    reliefEpsilon N T≤(1/power 100000)*(1/(T:Rat)*(1/(T:Rat))) := by
  have hn : T^2≤(N+1)^4*T^4 := Nat.le_trans
    (Nat.pow_le_pow_right (by omega) (by decide : 2≤4))
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hnq : (T:Rat)^2≤(((N+1)^4*T^4:Nat):Rat) := by exact_mod_cast hn
  have ht : (0:Rat)<(T:Rat) := Rat.natCast_pos.mpr (by omega)
  have hd : 0<power 100000*((T:Rat)*(T:Rat)) :=
    Rat.mul_pos (power_pos 100000) (Rat.mul_pos ht ht)
  have hm := Rat.mul_le_mul_of_nonneg_left hnq (power_nonneg 100000)
  have hm' : power 100000*((T:Rat)*(T:Rat))≤
      power 100000*(((N+1)^4*T^4:Nat):Rat) := by
    simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.mul_one] using hm
  have hh := (positive_inverse_bound _ _ hd hm').2
  have he : 1/(power 100000*((T:Rat)*(T:Rat)))=
      (1/power 100000)*(1/(T:Rat)*(1/(T:Rat))) := by
    simp only [Rat.div_def,Rat.inv_mul_rev]
    grind
  rw [he] at hh
  exact hh

theorem heightError_bounds (N T : Nat) (hT : 1≤T) :
    0≤heightError N T ∧ heightError N T≤1 ∧
      heightError N T≤7*(1/power 100000)*(1/(T:Rat)*(1/(T:Rat))) := by
  have hu := upper_factor_unit T hT
  have he := reliefEpsilon_bounds N T (by omega)
  have hs := reliefEpsilon_square_bound N T hT
  have hm := Rat.mul_le_mul_of_nonneg_right hu.2 he.1
  have hsmall : 7*(1/power 260:Rat)≤1 := by decide +kernel
  have hm1 := Rat.mul_le_mul_of_nonneg_left he.2 (by decide : (0:Rat)≤7)
  have hm2 := Rat.mul_le_mul_of_nonneg_left hs (by decide : (0:Rat)≤7)
  have hp := Rat.mul_nonneg hu.1 he.1
  unfold heightError
  grind

theorem heightError_margin (N T : Nat) (hT : 1≤T) :
    power 60000*heightError N T<rowMargin T := by
  have hb := (heightError_bounds N T hT).2.2
  have hm := Rat.mul_le_mul_of_nonneg_left hb (power_nonneg 60000)
  have hc : power 60000*(7*(1/power 100000))<PropW.muC := by decide +kernel
  have ht : (0:Rat)<(T:Rat) := Rat.natCast_pos.mpr (by omega)
  have hi := inverse_positive (T:Rat) ht
  have hs := Rat.mul_lt_mul_of_pos_right hc (Rat.mul_pos hi hi)
  unfold rowMargin
  grind

def selectedHeight (x : W) (o : SectionD.BinarySourceAssembly.Output) (v : Nat) : Rat :=
  (Con.refPoint o (SectionC.FixedGuardConstruction.sourceShift (srcN x) (CanB.un1 v))).z

theorem inputProfileScale_error (x : W) :
    7*inputProfileScale x=heightError (srcN x) (srcT x) := by
  unfold inputProfileScale heightError Con.boxPoint
  grind

theorem selected_height_corner (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (ho : Con.reference H x=some o) (q : Nat) (hq : q<1797) (k : Fin 3) :
    let v := Labels.labelAt (lface (layoutOf CanB.footP 1 CanB.e0) q) k
    (lH (selectedHeight x o) 1 (layoutOf CanB.footP 1 CanB.e0) v).abs≤4 ∧
    (lH (selectedHeight x o) 1 (layoutOf CanB.footP 1 CanB.e0) v-
      lH (baseHeight 1 (inputParameters x)) 1 (layoutOf CanB.footP 1 CanB.e0) v).abs≤
        heightError (srcN x) (srcT x) := by
  intro v
  let j := Labels.labelAt (SectionH.CountingExterior.ExteriorMesh.F0 q) k
  have hj : j<901 :=
    (fixed_face_support q hq j (TheoremT.labelAt_mem _ k)).1
  have hu := table_corner_unshift CanB.footP 1 CanB.e0 q hq k
  have hactual : lH (selectedHeight x o) 1 (layoutOf CanB.footP 1 CanB.e0) v=
      refH o (SectionC.FixedGuardConstruction.sourceShift (srcN x) j) := by
    unfold lH selectedHeight
    change (Con.refPoint o (SectionC.FixedGuardConstruction.sourceShift (srcN x)
      (Con.RefSem.unshift 1 (lorig 1 (layoutOf CanB.footP 1 CanB.e0) v)))).z=_
    rw [hu]
    rfl
  have hbase : lH (baseHeight 1 (inputParameters x)) 1 (layoutOf CanB.footP 1 CanB.e0) v=
      baseHeight (srcN x) (inputParameters x)
        (SectionC.FixedGuardConstruction.sourceShift (srcN x) j) := by
    unfold lH baseHeight
    rw [hu,Con.RefSem.unshift_shift]
  rw [hactual,hbase]
  refine ⟨(TheoremT.fixed_box H x src hx o ho j hj).2.2,?_⟩
  obtain ⟨d,hd0,hd7,hd⟩ := final_height_perturbation H x src hx o ho j hj
  have hT : 1≤srcT x := by
    rw [Interface.srcT_of_parse hx]
    exact ReliefSelection.sourceT_pos src hx
  have hnon := (heightError_bounds (srcN x) (srcT x) hT).1
  have hp : 0≤inputProfileScale x := by
    rw [←inputProfileScale_error] at hnon
    grind
  rw [hd]
  have hm := Rat.mul_le_mul_of_nonneg_left hd7 hp
  have hm0 := Rat.mul_nonneg hp hd0
  have he := inputProfileScale_error x
  apply abs_le_of <;> grind

end ConvexUnfolding.SectionJ.Canonical.Perturb

#print axioms ConvexUnfolding.SectionJ.Canonical.Perturb.heightError_margin
#print axioms ConvexUnfolding.SectionJ.Canonical.Perturb.selected_height_corner
