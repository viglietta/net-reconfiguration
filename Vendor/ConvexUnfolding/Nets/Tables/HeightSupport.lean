module

public import ConvexUnfolding.Nets.Tables.SlotExtract
public import ConvexUnfolding.Nets.Body.Closed
public import ConvexUnfolding.Nets.TheoremT.TableGeometry

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Sparse parameter support of the fixed height table

Two finite kernel checks certify that every table vertex has at most one of
the four box parameters and that the corners of every exterior face share
one parameter. Only zero integer coefficients and small labels are checked.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionH.FixedSupport.Cert (vtab glob)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI

def heightCoeff (r : VRec) (j : Nat) : SP :=
  if j=0 then r.b0 else if j=1 then r.b1 else if j=2 then r.b2 else r.g

def recordSupport (r : VRec) (p : Nat) : Bool :=
  (List.range 4).all (fun j => p==j || (heightCoeff r j).p==(heightCoeff r j).n)

def heightTag (j : Nat) : Nat :=
  if j<10 ∨ (285≤j ∧ j<289) then 4
  else if j=78 then 0 else if j=79 then 1 else if j=148 then 2 else 3

def zeroHeightRecord : VRec := ⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,0⟩

def heightRecord (j : Nat) : VRec := vtab.getD j zeroHeightRecord

def recordBaseHeight (G : CGlob) (r : VRec) (t : Nat → Rat) : Rat :=
  ((r.h0.val:Rat)+psum 4 (fun j => (heightCoeff r j).val*t j))/(G.dh:Rat)

def baseHeight (N : Nat) (t : Nat → Rat) (v : Nat) : Rat :=
  recordBaseHeight glob (heightRecord (Con.RefSem.unshift N v)) t

theorem recordSupport_zero (r : VRec) (p : Nat) (h : recordSupport r p=true)
    (j : Nat) (hj : j<4) (hne : j≠p) : (heightCoeff r j).val=0 := by
  have hz := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true,beq_iff_eq] at hz
  rcases hz with hp|hz
  · exact False.elim (hne hp.symm)
  · unfold SP.val
    rw [hz]
    omega

theorem recordBaseHeight_affine (G : CGlob) (r : VRec) (tag p : Nat)
    (hs : recordSupport r tag=true) (hp : p<4) (ht : tag=4 ∨ tag=p) (t : Nat → Rat) :
    recordBaseHeight G r t=(r.h0.val:Rat)/(G.dh:Rat)+
      t p*((heightCoeff r p).val/(G.dh:Rat)) := by
  have hc : ∀ j, j<4 → j≠p → (heightCoeff r j).val=0 := by
    intro j hj hne
    exact recordSupport_zero r tag hs j hj (by rcases ht with rfl|rfl <;> omega)
  unfold recordBaseHeight
  rw [psum_eq_single 4 p _ hp (fun j hj hne => by rw [hc j hj hne]; grind)]
  simp only [Rat.div_def]
  grind

/-- Equality to the relief-free height denoted by the existing vertex record. -/
theorem recordBaseHeight_pt (G : CGlob) (r : VRec) (t : Nat → Rat) (eps : Rat) :
    recordBaseHeight G r t=(r.pt G (t 3) (t 0) (t 1) (t 2) eps 0).z := by
  unfold recordBaseHeight VRec.pt
  simp only [psum_succ,psum_zero,heightCoeff,ite_true,ite_false,
    show ¬(1:Nat)=0 by decide,show ¬(2:Nat)=0 by decide,
    show ¬(2:Nat)=1 by decide,show ¬(3:Nat)=0 by decide,
    show ¬(3:Nat)=1 by decide,show ¬(3:Nat)=2 by decide]
  simp only [Rat.div_def]
  grind

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem fixed_vertex_support_check :
    vtab.zipIdx.all (fun ri => recordSupport ri.1 (heightTag ri.2))=true := by
  decide +kernel

theorem fixed_vertex_support (j : Nat) (hj : j<901) :
    recordSupport (heightRecord j) (heightTag j)=true := by
  have hj' : j<vtab.length := by rw [Con.RefSem.vtab_length]; exact hj
  have hr : vtab[j]?=some vtab[j] := List.getElem?_eq_getElem hj'
  have hs := List.all_eq_true.mp fixed_vertex_support_check (vtab[j],j)
    (List.mk_mem_zipIdx_iff_getElem?.mpr hr)
  simpa only [heightRecord,List.getD_eq_getElem?_getD,hr,Option.getD_some] using hs

def faceHeightParameter (f : Tri) : Nat :=
  if (triList f).contains 78 then 0 else if (triList f).contains 79 then 1
  else if (triList f).contains 148 then 2 else 3

theorem faceHeightParameter_lt (f : Tri) : faceHeightParameter f<4 := by
  unfold faceHeightParameter
  split <;> first | decide | (split <;> first | decide | (split <;> decide))

def faceHeightSupport (f : Tri) : Bool :=
  (triList f).all (fun j => j<901 && (heightTag j==4 || heightTag j==faceHeightParameter f))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem fixed_face_support_check :
    (List.range 1797).all (fun q => faceHeightSupport (lk 64 CF (0,0,0) q))=true := by
  decide +kernel

theorem fixed_face_support (q : Nat) (hq : q<1797) (j : Nat) (hj : j∈triList (F0 q)) :
    j<901 ∧ (heightTag j=4 ∨ heightTag j=faceHeightParameter (F0 q)) := by
  have hf := List.all_eq_true.mp fixed_face_support_check q (List.mem_range.mpr hq)
  rw [lkF] at hf
  have hj' := List.all_eq_true.mp hf j hj
  simpa only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] using hj'

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.fixed_vertex_support
#print axioms ConvexUnfolding.SectionJ.Registered.fixed_face_support
