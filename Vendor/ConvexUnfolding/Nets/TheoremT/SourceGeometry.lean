module

public import ConvexUnfolding.Nets.TheoremT.SourceBudget
public import ConvexUnfolding.Nets.TheoremT.TableGeometry

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Concrete root and layout bounds for the source-phase comparison

The bounded checks inspect only fixed integer footprint coordinates and the
three root constants. Every rim reflection is handled by its proved metric
identity, not by evaluating reflected layouts or propagated fields.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
  ConvexUnfolding.SectionC.CircuitBounds ConvexUnfolding.SectionH.FixedSupport
  ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
  ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity

def footprintBoxCheck (w : Nat) : Bool :=
  decide (-2*Cert.glob.dx≤(fpLook w).1) && decide ((fpLook w).1≤2*Cert.glob.dx) &&
    decide (-2*Cert.glob.dx≤(fpLook w).2) && decide ((fpLook w).2≤2*Cert.glob.dx)

set_option maxRecDepth 4096 in
theorem footprint_box_checked : (List.range 901).all footprintBoxCheck=true := by decide +kernel

theorem root_bounds_checked : RootBounds fpPt circumC := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold Box Bounded; decide +kernel
  · unfold Box Bounded; decide +kernel
  · unfold Box Bounded; decide +kernel
  · intro i hi
    rcases hi with rfl|rfl <;> (unfold Bounded; decide +kernel)

theorem footprint_box (w : Nat) (hw : w<901) : Box (fpPt w) 2 := by
  have hc := List.all_eq_true.mp footprint_box_checked w (List.mem_range.mpr hw)
  unfold footprintBoxCheck at hc
  rw [fpLook_eq w (by have := vtab_length_ge; omega)] at hc
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  have hD : (0:Rat)<(Cert.glob.dx:Rat) := by exact_mod_cast dx_pos
  have hDi : 0≤(Cert.glob.dx:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hD)
  have hmul : (Cert.glob.dx:Rat)*(Cert.glob.dx:Rat)⁻¹=1 := Rat.mul_inv_cancel _ (by grind)
  have h1 : -(2*(Cert.glob.dx:Rat))≤(fpX w:Rat) := by
    have hi : -(2*(Cert.glob.dx:Int))≤fpX w := by grind
    have hh := Rat.intCast_le_intCast.mpr hi
    simpa only [Rat.intCast_neg,Rat.intCast_mul,Rat.intCast_natCast,show ((2:Int):Rat)=2 by decide] using hh
  have h2 : (fpX w:Rat)≤(2:Rat)*(Cert.glob.dx:Rat) := by exact_mod_cast hc.1.1.2
  have h3 : -(2*(Cert.glob.dx:Rat))≤(fpY w:Rat) := by
    have hi : -(2*(Cert.glob.dx:Int))≤fpY w := by grind
    have hh := Rat.intCast_le_intCast.mpr hi
    simpa only [Rat.intCast_neg,Rat.intCast_mul,Rat.intCast_natCast,show ((2:Int):Rat)=2 by decide] using hh
  have h4 : (fpY w:Rat)≤(2:Rat)*(Cert.glob.dx:Rat) := by exact_mod_cast hc.2
  have a1 := Rat.mul_le_mul_of_nonneg_right h1 hDi
  have a2 := Rat.mul_le_mul_of_nonneg_right h2 hDi
  have a3 := Rat.mul_le_mul_of_nonneg_right h3 hDi
  have a4 := Rat.mul_le_mul_of_nonneg_right h4 hDi
  unfold Box Bounded fpPt
  simp only [Rat.div_def]
  constructor <;> constructor <;> grind

theorem lP_small_footprint (P : Nat → Q2) (N : Nat) (e : List Bool) (hP : FootprintAt P N)
    (w : Nat) (hw : w<285) : lP P N (layoutOf P N e) w=fpPt w := by
  have hp := hP w (by omega)
  rw [sourceShift_small N w hw] at hp
  unfold lP lpt
  rw [ite_eq_left (by omega)]
  exact hp

theorem root_bounds (P : Nat → Q2) (N : Nat) (e : List Bool) (hP : FootprintAt P N) :
    RootBounds (lP P N (layoutOf P N e)) circumC := by
  have h0 := lP_small_footprint P N e hP 0 (by omega)
  have h1 := lP_small_footprint P N e hP 1 (by omega)
  have h2 := lP_small_footprint P N e hP 2 (by omega)
  have hb : ∀ p, bary (lP P N (layoutOf P N e)) p=bary fpPt p := by
    intro p
    unfold bary
    rw [h0,h1,h2]
  unfold RootBounds
  simp only [h0,h2,hb]
  exact root_bounds_checked

theorem square_bound_six (a : Rat) (h : a*a≤32) : Bounded a 6 := by
  constructor
  · by_cases ha : -6≤a
    · exact ha
    · have hp : (6:Rat)< -a := by grind
      have h1 := Rat.mul_lt_mul_of_pos_left hp (show (0:Rat)<6 by decide)
      have h2 := Rat.mul_lt_mul_of_pos_right hp (show 0 < -a by grind)
      grind
  · by_cases ha : a≤6
    · exact ha
    · have hp : (6:Rat)<a := by grind
      have h1 := Rat.mul_lt_mul_of_pos_left hp (show (0:Rat)<6 by decide)
      have h2 := Rat.mul_lt_mul_of_pos_right hp (show 0<a by grind)
      grind

/-- Fixed footprint points and rim endpoints in box two imply the loose
box-eight bound after reflection in any nonzero rim direction. -/
theorem reflected_box (o d p : Q2) (ho : Box o 2) (hp : Box p 2) (hd : dot2 d d≠0) :
    Box (reflectPt o d p) 8 := by
  have hs := SectionJ.TheoremT.reflect_squared_distance o d p o hd
  rw [reflectPt_origin] at hs
  have hb := box_sub p o 2 2 hp ho
  have hx := (bounded_mul _ _ _ _ hb.1 hb.1).2
  have hy := (bounded_mul _ _ _ _ hb.2 hb.2).2
  have hxs := qsq_nonneg ((reflectPt o d p).1-o.1)
  have hys := qsq_nonneg ((reflectPt o d p).2-o.2)
  unfold sq dot sub at hs
  dsimp only at hs
  dsimp only [sub2] at hx hy
  have hrx := square_bound_six ((reflectPt o d p).1-o.1) (by grind)
  have hry := square_bound_six ((reflectPt o d p).2-o.2) (by grind)
  have ha := bounded_add _ _ _ _ ho.1 hrx
  have hb' := bounded_add _ _ _ _ ho.2 hry
  unfold Box Bounded at *
  constructor <;> constructor <;> grind

theorem original_corner_box (P : Nat → Q2) (N : Nat) (hP : FootprintAt P N)
    (q : Nat) (hq : q<1797) (k : Fin 3) :
    Box (P (SectionJ.Labels.labelAt ((extFaces N).getD q (0,0,0)) k)) 2 := by
  have hok := faceOK_at q hq
  have he := extFaces_getD N q hq
  generalize ht : extFaces0.getD q (0,0,0)=t at hok he
  obtain ⟨w0,w1,w2⟩ := t
  unfold Ext.faceOK at hok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨⟨⟨h0,h1⟩,h2⟩,_⟩ := hok
  rw [he]
  rcases Fib.CP.fin3 k with rfl|rfl|rfl
  · change Box (P (SectionC.FixedGuardConstruction.sourceShift N w0)) 2
    rw [hP w0 h0]
    exact footprint_box w0 h0
  · change Box (P (SectionC.FixedGuardConstruction.sourceShift N w1)) 2
    rw [hP w1 h1]
    exact footprint_box w1 h1
  · change Box (P (SectionC.FixedGuardConstruction.sourceShift N w2)) 2
    rw [hP w2 h2]
    exact footprint_box w2 h2

theorem rim_origin_box (P : Nat → Q2) (N : Nat) (hP : FootprintAt P N) (part : List Nat) :
    Box (P (partRim N part).1) 2 := by
  obtain ⟨j,hj,he⟩ := partRim_is_rim N part
  have hc := List.all_eq_true.mp rims_ok' j (List.mem_range.mpr hj)
  unfold rimOK at hc
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  have hsmall := hc.1.1
  have hp := hP (rimEdge j).1 (by omega)
  rw [sourceShift_small N _ hsmall] at hp
  rw [he,hp]
  exact footprint_box _ (by omega)

/-- Every exterior layout corner has a uniform bound, for every mask. -/
theorem layout_corner_box (P : Nat → Q2) (N : Nat) (e : List Bool) (hP : FootprintAt P N)
    (q : Nat) (hq : q<1797) (k : Fin 3) :
    Box (SectionJ.TheoremT.tableCorner P N e q k) 8 := by
  have hp := original_corner_box P N hP q hq k
  by_cases hl : ∃ part, part∈lowerParts N e ∧ q∈part
  · obtain ⟨part,hpart,hq'⟩ := hl
    rw [SectionJ.TheoremT.lower_table_corner P N e part hpart q hq' k]
    exact reflected_box _ _ _ (rim_origin_box P N hP part) hp (rim_dot_ne P N hP part)
  · have he := upper_face_layout P N e q (fun part hpart hq' => hl ⟨part,hpart,hq'⟩)
    change Box (lP P N (layoutOf P N e) (SectionJ.Labels.labelAt (lface (layoutOf P N e) q) k)) 8
    rw [he]
    have hv := Ext.X1H.orig_lt N q hq _ (SectionJ.TheoremT.labelAt_mem ((extFaces N).getD q (0,0,0)) k)
    unfold lP lpt
    rw [ite_eq_left hv]
    exact box_mono _ 2 8 hp (by decide)

theorem layout_getD_box (P : Nat → Q2) (N : Nat) (e : List Bool) (hP : FootprintAt P N)
    (q : Nat) (hq : q<1797) (k : Nat) (hk : k<3) :
    Box (lP P N (layoutOf P N e) ((triList (lface (layoutOf P N e) q)).getD k 0)) 8 := by
  have h := layout_corner_box P N e hP q hq (⟨k,hk⟩ : Fin 3)
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;>
    simpa [SectionJ.TheoremT.tableCorner,SectionJ.Labels.labelAt,triList] using h

#print axioms footprint_box_checked
#print axioms root_bounds
#print axioms layout_corner_box
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
