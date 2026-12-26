module
public import ConvexUnfolding.Nets.Canonical.WKeyPolynomials
public import ConvexUnfolding.Nets.Canonical.WDepthTables
public import ConvexUnfolding.Nets.Canonical.PerturbAlgebra
public import ConvexUnfolding.Nets.Canonical.WAxisScale

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# An integer lower bound for the positive pure-row coefficient

After multiplying velocities by a fixed dyadic denominator, coordinatewise
rounding down costs less than one per component. The fixed footprint bound
controls the change of every determinant row.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.FloorRows

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.FlatSep ConvexUnfolding.SectionC.DyadicBounds

noncomputable section

def scale : Rat := power 3072
def threshold : Int := 2^1075 + 2^810

def rounded (v : Point Rat) : IPt := ((scale*v.1).floor,(scale*v.2).floor)

def detI (u v : IPt) : Int := u.1*v.2-u.2*v.1

def raw (F : Nat → Nat → IPt) (c : Nat) : Int :=
  let a := dA c; let b := dB c; let i := dI c; let j := dJ c
  let k := dK c; let l := (k+1)%3; let f := if dAf c=0 then a else b
  let E := PureKeys.rawDiff (PureKeys.wIntegerPoint f l) (PureKeys.wIntegerPoint f k)
  let dE := PureKeys.rawDiff (F f l) (F f k)
  let w := PureKeys.rawDiff (PureKeys.wIntegerPoint b j) (PureKeys.wIntegerPoint a i)
  let dw := PureKeys.rawDiff (F b j) (F a i)
  (if dSg c=1 then 1 else -1)*(detI dE w+detI E dw)

theorem cast_raw (F : Nat → Nat → IPt) (c : Nat) :
    (raw F c : Rat)=rowC fcA (fun h k => toQ (F h k)) c := by
  simp only [raw,detI,PureKeys.rawDiff,PureKeys.wIntegerPoint,rowC,rowVal,compRow,pdet,cpt,toQ,sub,
    Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_add]
  split <;> simp

private theorem floor_error (v : Rat) : (v-(v.floor:Rat)).abs ≤ 1 := by
  have l := Rat.floor_le v
  have r := Rat.lt_floor_add_one v
  simp only [Rat.intCast_add,Rat.intCast_one] at r
  apply abs_le_of <;> grind

theorem floor_row_lower (U : Nat → Nat → Point Rat) (F : Nat → Nat → IPt)
    (he : ∀ h k, F h k=rounded (U h k)) (c : Nat) (ht : threshold≤raw F c) :
    muC≤rowC fcA U c := by
  let A := fun h k => toQ (F h k)
  let D := fun h k => sub (smul scale (U h k)) (A h k)
  have bound : NB D 2 := by
    intro h k
    simp only [D,A,he,rounded,n1,sub,smul,toQ]
    have x := floor_error (scale*(U h k).1)
    have y := floor_error (scale*(U h k).2)
    grind
  have total : smulF scale U=addF A D := by
    funext h k
    apply Prod.ext <;> simp only [D,addF,smulF,add,sub] <;> grind
  have eps := rowVal_bound fcA D 2 bound (dA c) (dB c) (dI c) (dJ c) (dAf c) (dK c) (dSg c)
  have norm (f i g j : Nat) : n1 (sub (cpt fcA f i) (cpt fcA g j))≤2*power 800 := by
    have a := w_flat_point_bound fcA f i
    have b := w_flat_point_bound fcA g j
    have d := n1_sub_le (cpt fcA f i) (cpt fcA g j)
    grind
  let f := if dAf c=0 then dA c else dB c
  have h1 := norm f ((dK c+1)%3) f (dK c)
  have h2 := norm (dB c) (dJ c) (dA c) (dI c)
  change (rowC fcA D c).abs≤(2*2)*(n1 (sub (cpt fcA f ((dK c+1)%3)) (cpt fcA f (dK c)))+
    n1 (sub (cpt fcA (dB c) (dJ c)) (cpt fcA (dA c) (dI c)))) at eps
  have reserve : 16*power 800 + scale*muC ≤ (threshold : Rat) := by decide +kernel
  have ct := (Rat.intCast_le_intCast).mpr ht
  rw [cast_raw] at ct
  have en := neg_abs_le (rowC fcA D c)
  have add := congrArg (fun V => rowC fcA V c) total
  rw [rowC_smul,rowC_add] at add
  have scalePos : 0<scale := power_pos _
  apply Rat.le_of_mul_le_mul_left _ scalePos
  change (threshold:Rat)≤rowC fcA A c at ct
  grind only

end
end ConvexUnfolding.SectionJ.Canonical.FloorRows
#print axioms ConvexUnfolding.SectionJ.Canonical.FloorRows.floor_row_lower
