module

public import ConvexUnfolding.Nets.TheoremT.ExteriorGridBasis
public import ConvexUnfolding.Nets.TheoremT.OrientationFacts
public import ConvexUnfolding.Nets.TheoremT.TableGeometry
public import ConvexUnfolding.Nets.TheoremT.S6

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A uniform side reserve for mixed exterior triangles

All exterior table corners, including independent reflections at different
rim hinges, lie on a single rational lattice. Consequently every positive
edge-versus-corner determinant exceeds the schedule's weak side reserve.
This includes a parallel translated edge from any third corner.
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorGrid

open Lean.Grind Std ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionJ
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionC.DyadicBounds

noncomputable section

theorem literal_den : Cert.glob.dx=footprintDen := by decide +kernel

set_option maxRecDepth 10000 in
theorem literal_rims : ∀ j : Fin 6,
    fpPt (rimEdge j.val).1=rayStart j.val ∧ fpPt (rimEdge j.val).2=rayEnd j.val ∧
    (rimEdge j.val).1<285 ∧ (rimEdge j.val).2<285 := by decide +kernel

theorem literal_corner (P : Nat → Q2) (N : Nat) (hP : FootprintAt P N)
    (q : Nat) (hq : q<1797) (k : Fin 3) :
    P (Labels.labelAt ((extFaces N).getD q (0,0,0)) k)=fpPt (Labels.labelAt (F0 q) k) := by
  rw [X1H.extFaces_getD N q hq,labelAt_shift]
  apply hP
  have hok := faceOK_at q hq
  change Ext.faceOK q (F0 q)=true at hok
  unfold Ext.faceOK at hok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hok
  rcases SectionI.Fib.CP.fin3 k with rfl|rfl|rfl
  · exact hok.1.1.1
  · exact hok.1.1.2
  · exact hok.1.2

theorem fp_grid (w : Nat) : Grid latticeDen (fpPt w) := by
  unfold fpPt
  rw [literal_den]
  exact direct_grid _ _

theorem rim_grid (P : Nat → Q2) (N : Nat) (hP : FootprintAt P N)
    (part : List Nat) (w : Nat) :
    Grid latticeDen (reflectPt (P (partRim N part).1)
      (sub2 (P (partRim N part).2) (P (partRim N part).1)) (fpPt w)) := by
  obtain ⟨j,hj,hr⟩ := partRim_is_rim N part
  obtain ⟨h1,h2,h3,h4⟩ := literal_rims ⟨j,hj⟩
  change fpPt (rimEdge j).1=rayStart j at h1
  change fpPt (rimEdge j).2=rayEnd j at h2
  change (rimEdge j).1<285 at h3
  change (rimEdge j).2<285 at h4
  have pa := hP (rimEdge j).1 (by omega)
  have pb := hP (rimEdge j).2 (by omega)
  rw [sourceShift_small N _ h3,h1] at pa
  rw [sourceShift_small N _ h4,h2] at pb
  rw [hr,pa,pb]
  change Grid latticeDen (rimMap j (fpPt w))
  unfold fpPt
  rw [literal_den]
  exact rim_image_grid ⟨j,hj⟩ _ _

theorem table_corner_grid (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (f : Nat) (hf : f<1797) (k : Fin 3) : Grid latticeDen (tableCorner P N e f k) := by
  by_cases h : ∃ part, part∈lowerParts N e ∧ f∈part
  · obtain ⟨part,hp,hf'⟩ := h
    rw [lower_table_corner P N e part hp f hf' k,literal_corner P N hP f hf k]
    exact rim_grid P N hP _ _
  · have he := upper_face_layout P N e f (fun part hp hf' => h ⟨part,hp,hf'⟩)
    have hv := X1H.orig_lt N f hf _ (labelAt_mem ((extFaces N).getD f (0,0,0)) k)
    change Grid latticeDen (lP P N (layoutOf P N e) (Labels.labelAt (lface (layoutOf P N e) f) k))
    rw [he]
    simp only [lP,lpt,hv,ite_true,literal_corner P N hP f hf k]
    exact fp_grid _

theorem reserve_le_lattice (x : W) : sideGap x≤1/(latticeDen*latticeDen) := by
  let J := SectionB.FiniteSchedule.rowGapExponent (coeffHeight x)
  let H := coeffHeight x
  calc
    sideGap x ≤ 1/power (J+H+1854) := Std.min_le_right
    _ ≤ 1/(latticeDen*latticeDen) :=
      SectionI.TheoremT.one_div_anti _ _ (Rat.mul_pos lattice_pos lattice_pos)
        (Rat.le_trans lattice_square_bound (power_mono 1854 (J+H+1854) (by omega)))

/-- Each pair of directed corner differences may choose its own face and rim. -/
theorem exterior_positive_side (x : W) (P : Nat → Q2) (N : Nat) (e : W)
    (hP : FootprintAt P N) (f g h i : Fin 1797) (a b c d : Fin 3)
    (hp : 0<det2 (sub2 (tableCorner P N e f a) (tableCorner P N e g b))
      (sub2 (tableCorner P N e h c) (tableCorner P N e i d))) :
    sideGap x≤det2 (sub2 (tableCorner P N e f a) (tableCorner P N e g b))
      (sub2 (tableCorner P N e h c) (tableCorner P N e i d)) := by
  apply Rat.le_trans (reserve_le_lattice x)
  exact det_gap lattice_pos
    (grid_sub (table_corner_grid P N e hP f f.isLt a) (table_corner_grid P N e hP g g.isLt b))
    (grid_sub (table_corner_grid P N e hP h h.isLt c) (table_corner_grid P N e hP i i.isLt d)) hp

#print axioms literal_rims
#print axioms exterior_positive_side
end
end ConvexUnfolding.SectionK.ExteriorGrid
