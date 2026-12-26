module

public import ConvexUnfolding.Nets.Tables.HeightSupport

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Unconditional slots for the relief-free fixed heights

For every exterior state and geometry, the literal nominal row on the inherited
relief-free height family has the eleven-slot form. The four used parameters
are the existing box coordinates t0,t1,t2,t3. No coefficient sign or linear-slot
vanishing is assumed or concluded here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionH.FixedSupport.Cert (glob)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)

def baseConstant (N v : Nat) : Rat :=
  ((heightRecord (Con.RefSem.unshift N v)).h0.val:Rat)/(glob.dh:Rat)

def baseSlope (N p v : Nat) : Rat :=
  ((heightCoeff (heightRecord (Con.RefSem.unshift N v)) p).val:Rat)/(glob.dh:Rat)

theorem labelAt_mapLabels (s : Nat → Nat) (f : Tri) (k : Fin 3) :
    Labels.labelAt (SectionC.HistoryPlan.mapLabels s f) k=s (Labels.labelAt f k) := by
  rcases Fib.CP.fin3 k with rfl|rfl|rfl <;> rfl

theorem table_corner_unshift (P : Nat → Q2) (N : Nat) (e : List Bool)
    (q : Nat) (hq : q<1797) (k : Fin 3) :
    Con.RefSem.unshift N
      (lorig N (layoutOf P N e) (Labels.labelAt (lface (layoutOf P N e) q) k))=
        Labels.labelAt (F0 q) k := by
  rw [TheoremT.table_corner_origin P N e q hq k,extFaces_getD N q hq,labelAt_mapLabels]
  exact Con.RefSem.unshift_shift N _

theorem baseHeight_face_corner (P : Nat → Q2) (N : Nat) (e : List Bool)
    (q : Nat) (hq : q<1797) (t : Nat → Rat) (k : Fin 3) :
    lH (baseHeight N t) N (layoutOf P N e) (Labels.labelAt (lface (layoutOf P N e) q) k)=
      lH (baseConstant N) N (layoutOf P N e) (Labels.labelAt (lface (layoutOf P N e) q) k)+
      t (faceHeightParameter (F0 q))*
        lH (baseSlope N (faceHeightParameter (F0 q))) N (layoutOf P N e)
          (Labels.labelAt (lface (layoutOf P N e) q) k) := by
  have hs := fixed_face_support q hq (Labels.labelAt (F0 q) k)
    (TheoremT.labelAt_mem (F0 q) k)
  unfold lH baseHeight baseConstant baseSlope
  rw [table_corner_unshift P N e q hq k]
  exact recordBaseHeight_affine glob _ _ _ (fixed_vertex_support _ hs.1)
    (faceHeightParameter_lt (F0 q)) hs.2 t

theorem gradient_eq_of_corners (P : Nat → Q2) (H K : Nat → Rat) (f : Tri)
    (h : ∀ k : Fin 3, H (Labels.labelAt f k)=K (Labels.labelAt f k)) :
    gradient P H f=gradient P K f := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  change H f.1=K f.1 at h0
  change H f.2.1=K f.2.1 at h1
  change H f.2.2=K f.2.2 at h2
  unfold gradient
  rw [h0,h1,h2]

theorem base_capG_affine (P : Nat → Q2) (N : Nat) (e : List Bool) (q : Nat) :
    ∃ j, j<5 ∧ ∃ g0 g1 : Q2, ∀ t,
      capG P (baseHeight N t) N (layoutOf P N e) q=add2 g0 (scale2 (t j) g1) := by
  by_cases hq : q<1797
  · let L := layoutOf P N e
    let j := faceHeightParameter (F0 q)
    refine ⟨j,by have := faceHeightParameter_lt (F0 q); omega,
      gradient (lP P N L) (lH (baseConstant N) N L) (lface L q),
      gradient (lP P N L) (lH (baseSlope N j) N L) (lface L q),?_⟩
    intro t
    unfold capG
    have he := gradient_eq_of_corners (lP P N L) (lH (baseHeight N t) N L)
      (fun v => lH (baseConstant N) N L v+t j*lH (baseSlope N j) N L v)
      (lface L q) (baseHeight_face_corner P N e q hq t)
    exact he.trans (gradient_affine (lP P N L) (lH (baseConstant N) N L)
      (lH (baseSlope N j) N L) (t j) (lface L q))
  · have hl : (layoutOf P N e).2.1.length=1797 := (layout_oinv P N e).1
    have hf : lface (layoutOf P N e) q=(0,0,0) := by
      unfold lface
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
      rfl
    refine ⟨0,by decide,(0,0),(0,0),?_⟩
    intro t
    unfold capG
    rw [hf]
    simp [gradient,sub2,det2,add2,scale2,Rat.sub_self,Rat.div_def,
      Rat.zero_mul,Rat.mul_zero,Rat.add_zero]

theorem base_capS_separateQuad (P : Nat → Q2) (N : Nat) (e : List Bool) (q : Nat) (p : Q2) :
    SeparateQuad2 (fun t => capS P (baseHeight N t) N (layoutOf P N e) q p) :=
  capS_separateQuad P N (layoutOf P N e) (baseHeight N) (base_capG_affine P N e) q p

theorem base_nominalValue_separateQuad (P : Nat → Q2) (nu : Rat) (O : Q2)
    (N : Nat) (e : List Bool) (q k : Nat) :
    SeparateQuad2 (fun t => nominalValue P (baseHeight N t) nu O N e q k) :=
  nominalValue_separateQuad P (baseHeight N) nu O N e (base_capS_separateQuad P N e) q k

/-- No sparse-height premise remains: it is proved for the actual table family. -/
theorem base_rowValue_separateQuad (P : Nat → Q2) (nu : Rat) (O : Q2)
    (N : Nat) (e : List Bool) (f g : Nat) (r : Row) :
    SeparateQuad (fun t => rowValue P (baseHeight N t) nu O N e f g r) :=
  rowValue_separateQuad P (baseHeight N) nu O N e (base_capS_separateQuad P N e) f g r

theorem base_rowValue_slots (P : Nat → Q2) (nu : Rat) (O : Q2)
    (N : Nat) (e : List Bool) (f g : Nat) (r : Row) (t : Nat → Rat) :
    rowValue P (baseHeight N t) nu O N e f g r=
      slotConstant (fun a => rowValue P (baseHeight N a) nu O N e f g r)+
      psum 5 (fun j => slotLinear (fun a => rowValue P (baseHeight N a) nu O N e f g r) j*t j+
        slotSquare (fun a => rowValue P (baseHeight N a) nu O N e f g r) j*t j*t j) :=
  separateQuad_slots (base_rowValue_separateQuad P nu O N e f g r) t

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.base_capG_affine
#print axioms ConvexUnfolding.SectionJ.Registered.base_rowValue_separateQuad
#print axioms ConvexUnfolding.SectionJ.Registered.base_rowValue_slots
