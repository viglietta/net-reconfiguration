module

public import ConvexUnfolding.Nets.Tables.SlotCandidateFields
public import ConvexUnfolding.Nets.FixedSupport.CrossFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Height records read from the vertex-table tree

`heightRecord` reads the fixed vertex table with `List.getD`, a walk of up to 900 cells in the
kernel. `heightRecordF` reads the same record from the literal tree `Cert.vtabT`, and
`baseConstantF`/`baseSlopeF` are `baseConstant`/`baseSlope` through it; the `_eq` theorems prove
them equal to the originals.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionH.FixedSupport.Cert (vtab vtabT vtab_get glob)

def heightRecordF (j : Nat) : VRec := (FastTable.get none vtabT j).getD zeroHeightRecord

theorem heightRecordF_eq : heightRecordF = heightRecord := by
  funext j
  unfold heightRecordF heightRecord
  rw [← vtab_get, FastTable.getD_eq]

def baseConstantF (N v : Nat) : Rat :=
  ((heightRecordF (SectionI.Con.RefSem.unshift N v)).h0.val:Rat)/(glob.dh:Rat)

theorem baseConstantF_eq : baseConstantF = baseConstant := by
  funext N v
  simp only [baseConstantF, baseConstant, heightRecordF_eq]

def baseSlopeF (N p v : Nat) : Rat :=
  ((heightCoeff (heightRecordF (SectionI.Con.RefSem.unshift N v)) p).val:Rat)/(glob.dh:Rat)

theorem baseSlopeF_eq : baseSlopeF = baseSlope := by
  funext N p v
  simp only [baseSlopeF, baseSlope, heightRecordF_eq]

end ConvexUnfolding.SectionJ.Registered
