import Bridge.EmitPortLink
import Bridge.EmitMoments

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open SectionI SectionI.Ext SectionI.TheoremT SectionI.Fib.CT SectionI.Fib.Hol
open SectionJ.TheoremT SectionJ.TheoremT.SourcePhase SectionJ.Registered
open SingleCut Chain Chain.Cuts ColumnFaces
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 560000
variable {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q L H C A k f : Nat} {mask : List Bool}

def sweep (s t : Rat) (u v : Q2) :=
  sourcePhases fpPt s (s+t) u.1 u.2 (add2 u v).1 (add2 u v).2

def phase (s t : Rat) (u v : Q2) (i : Nat) :=
  phaseAt ((sweep s t u v).getD i (0,(0,0)))

theorem vertices : fpPt 0 = (0,0) ∧ fpPt 1 = (1,0) ∧ fpPt 2 = (1/2,SectionC.SourcePlacement.rootY) ∧
    0 < SectionC.SourcePlacement.rootY := by decide +kernel

theorem initial_jump (s t : Rat) (u v : Q2) :
    sub2 (phase s t u v 0 (fpPt 0)) (phase s t u v 2 (fpPt 0)) =
      J2 (sub2 (scale2 s (fpPt 0)) u) := by
  unfold phase sweep
  rw [phase_zero fpPt s (s+t) u (add2 u v),phase_two fpPt s (s+t) u (add2 u v)]
  apply Prod.ext <;> simp only [sub2,scale2,J2] <;> grind only

theorem terminal_jump (s t : Rat) (u v : Q2) :
    sub2 (phase s t u v 1 (fpPt 1)) (phase s t u v 0 (fpPt 1)) =
      J2 (sub2 (scale2 t (fpPt 1)) v) := by
  unfold phase sweep
  rw [phase_one fpPt s (s+t) u (add2 u v),phase_zero fpPt s (s+t) u (add2 u v)]
  let r := SectionC.SourcePlacement.rootY
  have a : bary fpPt (0,0) = (1,0,0) := by decide +kernel
  have b : bary fpPt (1,0) = (0,1,0) := by decide +kernel
  have c : bary fpPt (0,1) = (1-1/2/r,-1/2/r,1/r) := by unfold r; decide +kernel
  have e : (1:Rat)/r*r=1 := Rat.div_mul_cancel (Rat.ne_of_gt vertices.2.2.2)
  have w : (1:Rat)/2/r*r=1/2 := Rat.div_mul_cancel (Rat.ne_of_gt vertices.2.2.2)
  have mid : (1:Rat)/2/r = (1/r)/2 := by unfold r; decide +kernel
  have root : fpPt 2 = (1/2,r) := vertices.2.2.1
  unfold ell
  rw [a,b,c,root,vertices.1,vertices.2.1]
  apply Prod.ext <;> simp only [sub2,scale2,J2,add2,tri3] <;> grind

theorem closing_jump (s t : Rat) (u v : Q2) :
    phase s t u v 2 (fpPt 2) = phase s t u v 1 (fpPt 2) := by
  unfold phase sweep
  rw [phase_two fpPt s (s+t) u (add2 u v),phase_one fpPt s (s+t) u (add2 u v)]
  apply Prod.ext <;> simp only [sub2,scale2,J2] <;> grind only

theorem perpendicular (x y : Q2) (m : Rat × Q2) :
    dot (sub y x) (sub (phaseAt m y) (phaseAt m x)) = 0 := by
  unfold dot sub phaseAt add2 scale2 J2
  grind only

theorem three_rigid (a b c : Q2)
    (ab : dot (sub (fpPt 1) (fpPt 0)) (sub b a) = 0)
    (bc : dot (sub (fpPt 2) (fpPt 1)) (sub c b) = 0)
    (ca : dot (sub (fpPt 0) (fpPt 2)) (sub a c) = 0) :
    ∃ m, phaseAt m (fpPt 0) = a ∧ phaseAt m (fpPt 1) = b ∧ phaseAt m (fpPt 2) = c := by
  refine ⟨(b.2-a.2,a),?_⟩
  obtain ⟨x,y,z,h⟩ := vertices
  simp only [x,y,z,dot,sub] at ab bc ca ⊢
  simp only [phaseAt,add2,scale2,J2]
  refine ⟨by apply Prod.ext <;> simp only <;> grind only,
    by apply Prod.ext <;> simp only <;> grind only,?_⟩
  have zero : SectionC.SourcePlacement.rootY * (a.2+(b.2-a.2)*(1/2)-c.2) = 0 := by grind only
  have hc := (Rat.mul_eq_zero.mp zero).resolve_left (Rat.ne_of_gt h)
  apply Prod.ext <;> simp only <;> grind only

end
end Bridge.Forward
