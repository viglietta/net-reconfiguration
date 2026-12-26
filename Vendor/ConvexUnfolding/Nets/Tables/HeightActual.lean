module

public import ConvexUnfolding.Nets.Tables.HeightSlots
public import ConvexUnfolding.Nets.PropW.Heights

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Actual preliminary heights and the selected-height remainder

PropW.vtab_dm_le. No numerical field or all-state evaluation.

The exact slot family is bound to actual preliminary rows. The final reference
height is its base value plus the selected profile, with profile in [0,7].
This does not yet estimate the resulting nominal row perturbation.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionH.FixedSupport.Cert (vtab glob)
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.SectionC.DyadicBounds (power)
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)

def inputParameters (x : W) (j : Nat) : Rat :=
  if j=0 then (Con.boxPoint (srcN x) (srcT x)).1
  else if j=1 then (Con.boxPoint (srcN x) (srcT x)).2.1
  else if j=2 then (Con.boxPoint (srcN x) (srcT x)).2.2.1
  else if j=3 then 1/(srcT x:Rat) else 0

def inputProfileScale (x : W) : Rat :=
  ((1/(srcT x:Rat))/power 768)*(Con.boxPoint (srcN x) (srcT x)).2.2.2

theorem recordHeight_perturb (G : CGlob) (r : VRec) (t : Nat → Rat) (eps d : Rat) :
    (r.pt G (t 3) (t 0) (t 1) (t 2) eps d).z=
      recordBaseHeight G r t+((t 3/power 768)*eps)*d := by
  rw [recordBaseHeight_pt G r t eps]
  unfold VRec.pt
  grind

theorem baseHeight_shift (N j : Nat) (t : Nat → Rat) :
    baseHeight N t (sourceShift N j)=recordBaseHeight glob (heightRecord j) t := by
  unfold baseHeight
  rw [Con.RefSem.unshift_shift]

theorem baseHeight_outside (N v : Nat) (t : Nat → Rat) (hv : 901+N≤v) :
    baseHeight N t v=0 := by
  have hu : Con.RefSem.unshift N v=v-N := by
    unfold Con.RefSem.unshift
    simp only [show ¬v<285 by omega,ite_false]
  unfold baseHeight heightRecord
  rw [hu,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by rw [Con.RefSem.vtab_length]; omega)]
  simp only [Option.getD_none]
  unfold recordBaseHeight
  have hc : ∀ j, (heightCoeff zeroHeightRecord j).val=0 := by
    intro j
    unfold heightCoeff zeroHeightRecord
    split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))
  rw [psum_zero' 4 _ (fun j _ => by rw [hc j]; grind)]
  change (0+0)/(glob.dh:Rat)=0
  simp only [Rat.add_zero,Rat.div_def,Rat.zero_mul]

theorem preliminary_height_base (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : Output) (ho : Con.preliminary x=some o)
    (v : Nat) (hv : NotSrc (srcN x) v) :
    refH o v=baseHeight (srcN x) (inputParameters x) v := by
  by_cases hlt : v<901+srcN x
  · obtain ⟨j,hj,rfl⟩ := Con.RefSem.notSrc_shift (srcN x) v hv hlt
    obtain ⟨r,hr,hp⟩ := Con.RefSem.refPoint_prelim_closed x src hx o ho j hj
    rw [baseHeight_shift]
    unfold heightRecord
    rw [List.getD_eq_getElem?_getD,hr,Option.getD_some,
      recordBaseHeight_pt glob r (inputParameters x) (Con.boxPoint (srcN x) (srcT x)).2.2.2]
    unfold refH
    rw [hp]
    rfl
  · unfold refH
    rw [Con.RefSem.refPoint_outside x src hx 0 0 o ho v (by omega),
      baseHeight_outside (srcN x) v (inputParameters x) (by omega)]

/-- The actual preliminary nominal row is exactly the table-family row. -/
theorem preliminary_row_base (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : Output) (ho : Con.preliminary x=some o)
    (e : W) (f g : Nat) (r : Row) :
    rowValue (refP o) (refH o) nuC circumC (srcN x) e f g r=
      rowValue (refP o) (baseHeight (srcN x) (inputParameters x))
        nuC circumC (srcN x) e f g r :=
  rowValue_congr (refP o) (refP o) (refH o) (baseHeight (srcN x) (inputParameters x))
    (srcN x) e (fun _ _ => rfl) (preliminary_height_base x src hx o ho) nuC circumC f g r

theorem preliminary_row_slots (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : Output) (ho : Con.preliminary x=some o)
    (e : W) (f g : Nat) (r : Row) :
    rowValue (refP o) (refH o) nuC circumC (srcN x) e f g r=
      slotConstant (fun t => rowValue (refP o) (baseHeight (srcN x) t) nuC circumC (srcN x) e f g r)+
      psum 5 (fun j =>
        slotLinear (fun t => rowValue (refP o) (baseHeight (srcN x) t) nuC circumC (srcN x) e f g r) j*
          inputParameters x j+
        slotSquare (fun t => rowValue (refP o) (baseHeight (srcN x) t) nuC circumC (srcN x) e f g r) j*
          inputParameters x j*inputParameters x j) := by
  rw [preliminary_row_base x src hx o ho]
  exact base_rowValue_slots (refP o) nuC circumC (srcN x) e f g r (inputParameters x)

/-- The selected profile bound is a proved property of the actual output. -/
theorem final_height_perturbation (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : Output) (ho : Con.reference H x=some o)
    (j : Nat) (hj : j<901) :
    ∃ d : Rat, 0≤d ∧ d≤7 ∧
      refH o (sourceShift (srcN x) j)=
        baseHeight (srcN x) (inputParameters x) (sourceShift (srcN x) j)+inputProfileScale x*d := by
  obtain ⟨r,d,hr,hd,hp⟩ := Con.RefSem.refPoint_box_reference H x src hx o ho j hj
  have hdm := PropW.vtab_dm_le j r hr
  have hdm' : (r.dm:Rat)≤7*(glob.dD:Rat) := by exact_mod_cast hdm
  have hD : (glob.dD:Rat)=65536 := rfl
  have hd7 : d≤7 := by
    have hh := hd.2
    rw [hD] at hh hdm'
    grind
  refine ⟨d,hd.1,hd7,?_⟩
  rw [baseHeight_shift]
  unfold heightRecord
  rw [List.getD_eq_getElem?_getD,hr,Option.getD_some]
  unfold refH
  rw [hp]
  exact recordHeight_perturb glob r (inputParameters x)
    (Con.boxPoint (srcN x) (srcT x)).2.2.2 d

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.preliminary_row_slots
#print axioms ConvexUnfolding.SectionJ.Registered.final_height_perturbation
