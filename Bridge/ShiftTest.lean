import ConvexUnfolding.Nets.Canonical.X1FracRows
import ConvexUnfolding.Nets.Canonical.X1CandTree
import ConvexUnfolding.Polyhedron.Source.SourcePlacement

namespace Bridge.Shift
open ConvexUnfolding SectionI SectionI.Ext SectionI.PropW SectionJ.Canonical
open ConvexUnfolding.SectionJ.Canonical.X1F
open ConvexUnfolding.SectionJ.Canonical.Frac (Fr FrP)

noncomputable section

def center : FrP := (halfF,(2^120+1,0,2^120*(2^120+2)-1))

def magnitude (x : Fr) := if Frac.leb Frac.zero x then x else Frac.neg x

def direction (c : ContactCode) (a : RowCode) :=
  dot2F (axisF c a) (sub2F (pointF c.1 a.2.1) center)

def safe (K D x y z : Fr) : Bool :=
  Frac.leb (Frac.mul nuW
    (Frac.add (magnitude D) (Frac.add (Frac.add (magnitude x) (magnitude y)) (magnitude z)))) K ||
  (Frac.eqb K Frac.zero && Frac.eqb (Frac.add (Frac.add x y) z) (magnitude D))

def test (c : ContactCode) (a : RowCode) : Bool :=
  let f := coefF VF c a
  match checkedSignF f with
  | none => false
  | some s =>
    let R := signedPolyF f s
    Frac.leb Frac.zero (KF R) && Frac.leb (Frac.div oneF (powF 1391)) (mLoF R) &&
    safe (KF R) (direction c a)
      (bCoefF R.2.1 0) (bCoefF R.2.2.1 1) (bCoefF R.2.2.2.1 2)

def check (i : Nat) : Bool :=
  let c := candFlatF i
  nominalContactCheckF2 c && (if c.2.2.1 = 0 then true else c.2.2.2.all (test c))

end
end Bridge.Shift
