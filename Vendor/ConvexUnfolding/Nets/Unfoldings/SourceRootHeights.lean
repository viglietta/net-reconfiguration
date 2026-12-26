module

public import ConvexUnfolding.Nets.Unfoldings.SourceField
public import ConvexUnfolding.Nets.Body.Closed

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The three actual source roots have zero reference height
Only the three literal root records
are checked; the statement holds for every constructor input and relief.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development
open Lean.Grind Std ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
  ConvexUnfolding.SectionH.FixedSupport ConvexUnfolding.SectionH.FixedSupport.Cert
  ConvexUnfolding.SectionC.FixedGuardConstruction

def rootHeightCheck (r : VRec) : Bool :=
  decide (r.h0.val=0) && decide (r.g.val=0) && decide (r.b0.val=0) &&
    decide (r.b1.val=0) && decide (r.b2.val=0) && decide (r.dm=0)

theorem rootHeight_checked : (List.range 3).all (fun c =>
    match vtab[c]? with | some r => rootHeightCheck r | none => false)=true := by
  decide +kernel

theorem reference_root_heights (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) (c : Nat) (hc : c<3) : Ext.refH o c=0 := by
  obtain ⟨r,d,hr,hd,hp⟩ := Con.RefSem.refPoint_box_reference H x src hx o href c (by omega)
  have hchecked := List.all_eq_true.mp rootHeight_checked c (List.mem_range.mpr hc)
  rw [hr] at hchecked
  simp only [rootHeightCheck,Bool.and_eq_true,decide_eq_true_eq] at hchecked
  obtain ⟨⟨⟨⟨⟨hh,hg⟩,hb0⟩,hb1⟩,hb2⟩,hdm⟩ := hchecked
  have hD : (glob.dD:Rat)=65536 := rfl
  have hdz : d=0 := by
    unfold DOk at hd
    rw [hdm,hD] at hd
    grind
  have hshift : sourceShift (srcN x) c=c := by
    unfold sourceShift
    rw [ite_eq_left (by omega)]
  rw [hshift] at hp
  unfold Ext.refH
  rw [hp]
  change (r.pt glob _ _ _ _ _ d).z=0
  unfold VRec.pt
  rw [hh,hg,hb0,hb1,hb2,hdz]
  grind

#print axioms reference_root_heights
end ConvexUnfolding.SectionJ.Development
