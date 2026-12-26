module

public import ConvexUnfolding.Nets.TheoremT.ExteriorGridAlgebra

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A common grid for the six reflected exterior patches

Three affine basis points certify each rim reflection on the entire
integer footprint grid. The binding to the original vertex table is
in ExteriorSideGap.
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorGrid

open Lean.Grind

def footprintDen : Nat := 460688772561223309599799143187044543041424408444319978124120916671223094119869626764623910049658318925807228200278945420610127970117510812502274694871485736009334784
def rimMultiplier : Nat := 1766847064778384329583297500742918518485939888445450703929220321853308930
def latticeDen : Rat := ((footprintDen : Rat)*(rimMultiplier : Rat))

def rimVertex : Nat → Rat × Rat
  | 3 => (-664613997892457936451903530140172289/1329227995784915872903807060280344576,-1/2)
  | 4 => (1/2,-664613997892457936451903530140172289/1329227995784915872903807060280344576)
  | 5 => (1993841993677373809355710590420516865/1329227995784915872903807060280344576,-1/2)
  | 6 => (1993841993677373809355710590420516865/1329227995784915872903807060280344576,664613997892457936451903530140172289/1329227995784915872903807060280344576)
  | 7 => (664613997892457936451903530140172287/1329227995784915872903807060280344576,1993841993677373809355710590420516865/1329227995784915872903807060280344576)
  | 8 => (-664613997892457936451903530140172289/1329227995784915872903807060280344576,664613997892457936451903530140172289/1329227995784915872903807060280344576)
  | _ => (0,0)

def rayStart (j : Nat) := rimVertex (min (3+j) (3+(j+1)%6))
def rayEnd (j : Nat) := rimVertex (max (3+j) (3+(j+1)%6))
def diff (p q : Rat × Rat) := (p.1-q.1,p.2-q.2)

def reflected (o d p : Rat × Rat) : Rat × Rat :=
  let dx := p.1-o.1
  let dy := p.2-o.2
  let s := 2*(dx*d.1+dy*d.2)/(d.1*d.1+d.2*d.2)
  (o.1+(s*d.1-dx),o.2+(s*d.2-dy))

def rimMap (j : Nat) := reflected (rayStart j) (diff (rayEnd j) (rayStart j))
def offset (R : Rat × Rat → Rat × Rat) := R (0,0)
def xstep (R : Rat × Rat → Rat × Rat) (h : Rat) := diff (R (1/h,0)) (offset R)
def ystep (R : Rat × Rat → Rat × Rat) (h : Rat) := diff (R (0,1/h)) (offset R)

theorem reflected_affine (o d : Rat × Rat) (h x y : Rat) :
    let R := reflected o d
    R (x/h,y/h)=((offset R).1+x*(xstep R h).1+y*(ystep R h).1,
                  (offset R).2+x*(xstep R h).2+y*(ystep R h).2) := by
  obtain ⟨a,b⟩ := o
  obtain ⟨u,v⟩ := d
  apply Prod.ext <;>
    simp only [reflected,offset,xstep,ystep,diff,Rat.div_def] <;> grind

set_option maxRecDepth 10000 in
theorem six_bases : ∀ j : Fin 6,
    checkedGrid latticeDen (offset (rimMap j.val))=true ∧
    checkedGrid latticeDen (xstep (rimMap j.val) (footprintDen : Rat))=true ∧
    checkedGrid latticeDen (ystep (rimMap j.val) (footprintDen : Rat))=true := by
  decide +kernel

theorem rim_image_grid (j : Fin 6) (x y : Int) :
    Grid latticeDen (rimMap j.val ((x : Rat)/(footprintDen : Rat),(y : Rat)/(footprintDen : Rat))) := by
  obtain ⟨hc,ha,hb⟩ := six_bases j
  have he := reflected_affine (rayStart j.val) (diff (rayEnd j.val) (rayStart j.val))
    (footprintDen : Rat) (x : Rat) (y : Rat)
  change rimMap j.val _=_ at he
  rw [he]
  exact grid_int_affine (checked_grid _ _ hc) (checked_grid _ _ ha) (checked_grid _ _ hb) x y

theorem direct_grid (x y : Int) :
    Grid latticeDen ((x : Rat)/(footprintDen : Rat),(y : Rat)/(footprintDen : Rat)) := by
  have hn : (footprintDen : Rat)≠0 := by decide +kernel
  have hc : ((rimMultiplier : Int) : Rat)=(rimMultiplier : Rat) := by decide +kernel
  refine ⟨x*(rimMultiplier : Int),y*(rimMultiplier : Int),?_,?_⟩ <;>
    simp only [latticeDen,Rat.intCast_mul,hc] <;>
    first | have h := Rat.div_mul_cancel (a := (x : Rat)) hn; grind
          | have h := Rat.div_mul_cancel (a := (y : Rat)) hn; grind

theorem lattice_pos : 0<latticeDen := by decide +kernel
theorem lattice_square_bound : latticeDen*latticeDen≤(2:Rat)^1854 := by decide +kernel

#print axioms six_bases
#print axioms rim_image_grid
#print axioms direct_grid
end ConvexUnfolding.SectionK.ExteriorGrid
