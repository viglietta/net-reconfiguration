import Bridge.RootTurn

namespace Bridge.Forward.Fan.Root
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open SectionI SectionI.PropW SectionI.Strong SectionI.TheoremT
open SectionC.DyadicBounds SectionC.CircuitBounds RationalArea
open SingleCut Chain Chain.Cuts ColumnFaces
open Chain.Patch (dart)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 650000
open SectionI.Val GuardErrors
variable {fs : List Bool} {x y z : Column.Triangle} {c a b u v : Nat}
variable {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f L : Nat} {mask : List Bool}
    (s : Scene I reg p q H C A k f mask)

def small (s : Scene I reg p q H C A k f mask) := CornerBounds.loss (t k) s.B

def Sized (I : Instance n) (p q C i : Nat) := PtBits (Patch.vertex I.problem p q i) C

theorem sized (bit : C = Concrete.bits I p q H) (hx : listed I x) (h : Column.corner x v) :
    Sized I p q C v := by
  obtain ⟨e,m⟩ := chart_entry I p q H hx h
  rw [Sized,← e,bit]
  exact Emit.points_bits _ _ m

private theorem up (X : Q3) (m : PtBits X C) : PtBits ⟨X.x,X.y,0⟩ (C+2) := by
  have h : Con.ratBits 0 ≤ 2 := by decide +kernel
  exact ⟨Nat.le_trans m.1 (by omega), Nat.le_trans m.2.1 (by omega), by dsimp; omega⟩

theorem gap (ac : Sized I p q C c) (aa : Sized I p q C a) (ab : Sized I p q C b)
    (t : Turn (position I.problem p q) c a b) :
    radius (12*(C+2)) ≤ det (back (position I.problem p q) c a)
      (back (position I.problem p q) c b) := by
  let o : Q3 := ⟨0,0,1⟩
  have zero : Con.ratBits 0 ≤ C+2 := Nat.le_trans (by decide +kernel : Con.ratBits 0 ≤ 2) (by omega)
  have top : PtBits o (C+2) := ⟨zero,zero,Nat.le_trans (by decide +kernel : Con.ratBits 1 ≤ 2) (by omega)⟩
  have eq (X Y Z : Q3) : Val.orient ⟨X.x,X.y,0⟩ ⟨Y.x,Y.y,0⟩ ⟨Z.x,Z.y,0⟩ o =
      det (sub (Faces.xy X) (Faces.xy Y)) (sub (Faces.xy X) (Faces.xy Z)) := by
    simp only [Val.orient,det3,dot3,cross3,sub3,o,Faces.xy,det,sub]
    grind only
  unfold Turn back position at t
  rw [← eq] at t
  have l := orient_gap _ _ _ _ _ (up _ ac) (up _ aa) (up _ ab) top (Rat.ne_of_gt t)
  rw [eq] at l t
  have := radius_pos (12*(C+2))
  unfold back position radius at *
  grind only

theorem room (fine : Precision I.problem p q L) : small s < unit I.problem/64 := by
  have low := unit_lower fine.two
  have top := s.reserve (2*Padded.count I.problem + 600 + 6) (by unfold fractionBits; omega)
  rw [radius_plus,show radius 6 = 1/64 by decide +kernel] at top
  unfold small
  grind only

theorem budget (s : Emit.Fixed.Tuning) (I : Emit.Fixed.Input) :
    12*(s.C I + 2) ≤ fractionBits (Padded.count I.2.problem) (s.f I)+150 := by
  have h := s.windows I
  unfold Emit.Fixed.Tuning.width GuardBudget.bits GuardErrors.precision at h
  unfold fractionBits
  omega

end
end Bridge.Forward.Fan.Root
