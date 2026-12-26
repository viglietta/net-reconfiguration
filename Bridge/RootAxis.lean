import Bridge.RootGap
import Bridge.PatchInternal

namespace Bridge.Forward.Fan.Root
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open SectionI SectionI.PropW SectionI.Strong SectionI.TheoremT
open SectionC.DyadicBounds SectionC.CircuitBounds RationalArea
open SingleCut Chain Chain.Cuts ColumnFaces
open Chain.Patch (dart)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 650000
variable {fs : List Bool} {x y z : Column.Triangle} {c a b u v : Nat}
variable {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f L : Nat} {mask : List Bool}
    (s : Scene I reg p q H C A k f mask)

private theorem strict {x y z : Rat} (h : x < y) (m : y ≤ z) : x < z := by grind only

private theorem interpolate (P : Nat → Point Rat) (δ : Rat)
    (ab : δ < det (back P c a) (back P c b))
    (bu : δ < det (back P c b) (back P c u))
    (uv : δ < det (back P c u) (back P c v))
    (au : Turn P c a u) (bv : Turn P c b v) :
    let E := add (back P c b) (back P c u)
    ((∀ i, i = c ∨ i = u ∨ i = v → i ≠ c → det E (sub (P i) (P c)) < -δ) ∧
     (∀ i, i = c ∨ i = a ∨ i = b → i ≠ c → δ < det E (sub (P i) (P c)))) := by
  simp only [Turn,back,det,sub,add] at *
  constructor <;> intro i cases ne <;> rcases cases with rfl|rfl|rfl <;> grind only

def NoInterior (x y : Column.Triangle) :=
  ∀ i, Column.corner x i → Column.corner y i → i < 3

theorem Pass.apart (h : Routing.At (reg.full.kept mask) (Sequence.flags I.problem))
    (fine : Precision I.problem p q L) (bit : C = Concrete.bits I p q H)
    (big : 12*(C+2) ≤ fractionBits (Padded.count I.problem) f + 150)
    (hx : listed I x) (hy : listed I y) (hc : c < 3)
    (cx : Column.corner x c) (cy : Column.corner y c)
    (sole : NoInterior x y) (split : ¬ Same D M mask c x y)
    (path : Pass (Sequence.flags I.problem) c x y) :
    Drawing.Apart (s.actual (Fan.index D x)) (s.actual (Fan.index D y)) := by
  have low : c < 2 := by
    by_cases e : c = 2
    · subst c
      have := sole 3 path.top.1 path.top.2
      omega
    omega
  obtain ⟨a,b,wx⟩ := around cx
  obtain ⟨u,v,wy⟩ := around cy
  have ca := (endpoints wx.darts.1).2
  have cb := (endpoints wx.darts.2).1
  have cu := (endpoints wy.darts.1).2
  have cv := (endpoints wy.darts.2).1
  have ab := wx.turn fine hx
  have uv := wy.turn fine hy
  have bu : Turn (position I.problem p q) c b u := by
    rcases path.turn fine low hx hy wx wy with ⟨rfl,ge⟩|turn
    · have := sole _ cb cu
      omega
    · exact turn
  have A := near_cone fine low hx ca ab.ne.1
  have B := near_cone fine low hx cb ab.ne.2
  have U := near_cone fine low hy cu uv.ne.1
  have V := near_cone fine low hy cv uv.ne.2
  let P := position I.problem p q
  let E := add (back P c b) (back P c u)
  have norm : n1 E ≤ 128 := Rat.le_trans (n1_add_le _ _) (by
    have := B.norm
    have := U.norm
    unfold P
    grind only)
  have out (i : Nat) (hi : Here I.problem i) : 1/16 ≤ dot E (sub (P c) (P i)) := by
    have center := cone fine low (here_iff.mp hi).2 (show c ≠ i by have := (here_iff.mp hi).1; omega)
    have l := B.dot_min center
    have r := U.dot_min center
    simp only [E,P,back,sub,add,dot] at l r ⊢
    grind only
  have sc := sized bit hx cx
  have sa := sized bit hx ca
  have sb := sized bit hx cb
  have su := sized bit hy cu
  have sv := sized bit hy cv
  have cost := s.reserve _ big
  obtain ⟨le,ri⟩ := interpolate P (err s)
    (strict cost (gap sc sa sb ab)) (strict cost (gap sc sb su bu))
    (strict cost (gap sc su sv uv)) (A.trans B U ab bu) (B.trans U V bu uv)
  exact Drawing.Apart.symm (steady s hy hx E norm (a:=c)
    (fun i hi => le i (wy.parts hi)) (fun i hi => ri i (wx.parts hi))
    (strict (room s fine) ((path.move s h fine low E out).resolve_left split)))

end
end Bridge.Forward.Fan.Root
