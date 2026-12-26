import Bridge.RootOrder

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

theorem Pass.move (h : Routing.At (reg.full.kept mask) (Sequence.flags I.problem))
    (fine : Precision I.problem p q L)
    (hc : c < 2) (E : Point Rat)
    (out : ∀ i, Here I.problem i →
      1/16 ≤ dot E (sub (position I.problem p q c) (position I.problem p q i)))
    (path : Pass (Sequence.flags I.problem) c x y) :
    Same D M mask c x y ∨ unit I.problem/64 ≤ det E (sub (velocity s x c) (velocity s y c)) := by
  have up := unit_pos I.problem
  induction path with
  | @one x y v m hx e hy g =>
    have hv := FanPath.subset I.problem (by omega : c < 3) m
    by_cases yes : reg.full.kept mask v c
    · have lim := (here_iff.mp hv).1
      exact .inl (step reg hx hy (by omega : c ≠ v) (reg.full.sym _ _ _ yes)
        (endpoints e).2 (endpoints e).1 (endpoints g).1 (endpoints g).2)
    right
    refine Rat.le_trans ?_ (radial_shift s h fine hv hc yes hx e hy g E
      (fun i hi => Rat.le_trans (by decide +kernel : (0:Rat) ≤ 1/16) (out i hi)))
    have lo := charge_min fine hv
    have pos : 0 ≤ charge I.problem p q v := by grind only
    have := Rat.mul_le_mul_of_nonneg_left (out v hv) pos
    grind only
  | @trans x y z _ _ l r =>
    rcases l with same|gap
    · rcases r with glued|large
      · exact .inl (same.trans glued)
      · right
        rw [Same.velocity_eq s same]
        exact large
    right
    rcases r with glued|large
    · rw [← Same.velocity_eq s glued]
      exact gap
    · have add : det E (sub (velocity s x c) (velocity s z c)) =
          det E (sub (velocity s x c) (velocity s y c)) +
          det E (sub (velocity s y c) (velocity s z c)) := by
        simp only [det,sub]
        grind only
      grind only

theorem Pass.top (path : Pass fs 2 x y) : Column.corner x 3 ∧ Column.corner y 3 := by
  induction path with
  | @one x y v m hx e hy g =>
    have : v = 3 := by simpa [FanPath.source] using m
    subst v
    exact ⟨(endpoints e).1,(endpoints g).2⟩
  | trans _ _ l r => exact ⟨l.1,r.2⟩

end
end Bridge.Forward.Fan.Root
