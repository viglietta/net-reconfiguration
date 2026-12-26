import Bridge.DiskPairs
import Bridge.FlagEdges

namespace Bridge.DiskPairs
open ConvexUnfolding.SectionI.H1Cert
open Bridge.Column FlagEdges
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def tri (i : Nat) : Triangle := templateFaces.getD i (0,0,0)
def corners (t : Triangle) : List Nat := [t.1,t.2.1,t.2.2]
def common (p : Nat × Nat) :=
  (corners (tri p.1)).filter fun x => (corners (tri p.2)).contains x
def side (p : Nat × Nat) : Nat × Nat :=
  sorted ((common p).getD 0 0) ((common p).getD 1 0)

def test (p : Nat × Nat) : Bool :=
  let s := side p
  decide (p.1 < p.2 ∧ p.2 < 137 ∧ s.1 < s.2) &&
  (common p).contains s.1 && (common p).contains s.2

theorem good : pairs.all test = true := by decide +kernel

theorem once : (pairs.map side).Nodup := by decide +kernel

theorem distinct : templateFaces.Nodup := by decide +kernel

def rim (x y : Nat) : Triangle :=
  if x == 1 then (1,2,12) else if y == 1 then (0,1,8) else (0,3,2)

def lookup (f : Triangle) (x y : Nat) : Bool :=
  if x < y then
    if y < 3 then f == rim x y else (pairs.map side).contains (x,y)
  else true

theorem listed : templateFaces.all (fun f =>
    (corners f).all (fun x => (corners f).all (lookup f x))) = true := by
  decide +kernel

end Bridge.DiskPairs
