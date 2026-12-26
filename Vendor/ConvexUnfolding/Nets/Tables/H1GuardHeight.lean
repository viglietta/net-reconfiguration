module

public import ConvexUnfolding.Nets.Tables.H1GuardAffine

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Actual guard heights as affine template heights and bounded relief

All arithmetic transfer is proved with abstract denominators before the fixed
table is instantiated. Inactive guards have identically zero relief. The two
active guards have the actual constructor profile in [0,7].
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionH.FixedSupport.Cert (glob vtab)
open ConvexUnfolding.SectionI.H1Cert (guardSpec)
open ConvexUnfolding.SectionC.FixedGuardData (guardVertex)
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.SectionC.DyadicBounds (power power_ne_zero)
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)

def h1Affine (z : Nat) (a b c : Rat) : Rat :=
  (1-(h1TemplatePoint z).1-(h1TemplatePoint z).2)*a+
    (h1TemplatePoint z).1*b+(h1TemplatePoint z).2*c

def h1MacroBase (j z : Nat) : Rat :=
  let g := guardSpec j
  h1Affine z
    ((heightRecord g.corners.1).h0.val/(glob.dh:Rat))
    ((heightRecord g.corners.2.1).h0.val/(glob.dh:Rat))
    ((heightRecord g.corners.2.2).h0.val/(glob.dh:Rat))

def h1GuardRho (j : Nat) (t : Nat → Rat) : Rat := t 3/power (h1GuardPower j)

theorem h1_affine_decode (D Q : Nat) (X Y r a b c : Int)
    (hD : (D:Rat)≠0)
    (h : (D:Int)*r=((D:Int)-X-Y)*a+X*b+Y*c) :
    (r:Rat)/(Q:Rat)=
      (1-(X:Rat)/(D:Rat)-(Y:Rat)/(D:Rat))*((a:Rat)/(Q:Rat))+
        ((X:Rat)/(D:Rat))*((b:Rat)/(Q:Rat))+
        ((Y:Rat)/(D:Rat))*((c:Rat)/(Q:Rat)) := by
  have hh := congrArg (fun x : Int => (x:Rat)) h
  simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_add,Rat.intCast_natCast] at hh
  have hi := Rat.mul_inv_cancel (D:Rat) hD
  simp only [Rat.div_def]
  grind

theorem h1_coefficient_decode (K E D : Nat) (G S Z : Int)
    (hK : (K:Rat)≠0) (hE : (E:Rat)≠0) (hD : (D:Rat)≠0)
    (h : ((K*E:Nat):Int)*G=S*Z*(D:Int)) :
    (G:Rat)/(D:Rat)=(S:Rat)*((Z:Rat)/(E:Rat))/(K:Rat) := by
  have hh := congrArg (fun x : Int => (x:Rat)) h
  simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.natCast_mul] at hh
  have hiK := Rat.mul_inv_cancel (K:Rat) hK
  have hiE := Rat.mul_inv_cancel (E:Rat) hE
  have hiD := Rat.mul_inv_cancel (D:Rat) hD
  simp only [Rat.div_def]
  grind

theorem h1_record_base (G : CGlob) (r : VRec) (t : Nat → Rat)
    (h0 : r.b0.val=0) (h1 : r.b1.val=0) (h2 : r.b2.val=0) :
    recordBaseHeight G r t=(r.h0.val:Rat)/(G.dh:Rat)+t 3*((r.g.val:Rat)/(G.dh:Rat)) := by
  unfold recordBaseHeight
  simp only [psum_succ,psum_zero,heightCoeff,ite_true,ite_false,
    show ¬(1:Nat)=0 by decide,show ¬(2:Nat)=0 by decide,
    show ¬(2:Nat)=1 by decide,show ¬(3:Nat)=0 by decide,
    show ¬(3:Nat)=1 by decide,show ¬(3:Nat)=2 by decide,h0,h1,h2,
    Rat.intCast_zero,Rat.zero_mul,Rat.add_zero,Rat.zero_add,Rat.div_def]
  grind

theorem h1_guard_base_height (j z : Nat) (hj : j<13) (hz : z<71) (t : Nat → Rat) :
    recordBaseHeight glob (heightRecord (guardVertex (guardSpec j) z)) t=
      h1MacroBase j z+(h1GuardSign j:Rat)*h1GuardRho j t*h1TemplateHeight z := by
  obtain ⟨_,_,ha,hg,h0,h1,h2,_⟩ := h1_guard_table_facts j z hj hz
  have hxy : (h1XYDen:Rat)≠0 := by decide +kernel
  have he : (h1HDen:Rat)≠0 := by decide +kernel
  have hd : (glob.dh:Rat)≠0 := by decide +kernel
  have hk : ((2^h1GuardPower j:Nat):Rat)≠0 := by
    rw [Rat.natCast_pow]
    exact power_ne_zero _
  have hb := h1_affine_decode h1XYDen glob.dh (h1TemplateRow z).1
    (h1TemplateRow z).2.1 _ _ _ _ hxy ha
  have hc := h1_coefficient_decode (2^h1GuardPower j) h1HDen glob.dh
    _ _ _ hk he hd hg
  rw [h1_record_base glob _ t h0 h1 h2]
  change (_:Rat)=_
  change (heightRecord (guardVertex (guardSpec j) z)).h0.val/(glob.dh:Rat)=h1MacroBase j z at hb
  rw [hb,hc]
  simp only [h1GuardRho,h1TemplateHeight,power,Rat.natCast_pow,Rat.natCast_ofNat,Rat.div_def]
  grind

/-- The actual selected relief, retaining the zero-profile information. -/
theorem h1_guard_actual_height (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : Output) (ho : Con.reference H x=some o)
    (j z : Nat) (hj : j<13) (hz : z<71) :
    ∃ d : Rat, 0≤d ∧ d≤7 ∧ (2≤j → d=0) ∧
      refH o (sourceShift (srcN x) (guardVertex (guardSpec j) z))=
        h1MacroBase j z+(h1GuardSign j:Rat)*h1GuardRho j (inputParameters x)*
          h1TemplateHeight z+inputProfileScale x*d := by
  obtain ⟨r,d,hr,hd,hp⟩ := Con.RefSem.refPoint_box_reference H x src hx o ho
    (guardVertex (guardSpec j) z) (h1_guard_vertex_lt j z hj hz)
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
  unfold refH
  rw [hp]
  change (r.pt glob (inputParameters x 3) (inputParameters x 0)
    (inputParameters x 1) (inputParameters x 2) (Con.boxPoint (srcN x) (srcT x)).2.2.2 d).z=_
  rw [recordHeight_perturb,←hrec,h1_guard_base_height j z hj hz]
  rfl

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.h1_guard_base_height
#print axioms ConvexUnfolding.SectionJ.Registered.h1_guard_actual_height
