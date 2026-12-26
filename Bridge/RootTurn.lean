import Bridge.RootCone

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
variable {ι : Type} {d : Problem ι} {p q L : Nat}

def wedge (c : Nat) (x : Column.Triangle) (a b : Nat) :=
  x = (c,a,b) ∨ x = (a,b,c) ∨ x = (b,c,a)

theorem around (h : Column.corner x c) : ∃ a b, wedge c x a b := by
  obtain ⟨i,j,k⟩ := x
  rcases h with h|h|h
  · exact ⟨j,k,.inl (by rw [h])⟩
  · exact ⟨k,i,.inr (.inr (by rw [h]))⟩
  · exact ⟨i,j,.inr (.inl (by rw [h]))⟩

theorem wedge.parts (w : wedge c x a b) (m : Column.corner x v) : v = c ∨ v = a ∨ v = b := by
  rcases w with rfl|rfl|rfl <;> simp only [Column.corner] at m <;> grind only

theorem wedge.darts (w : wedge c x a b) : dart x c a ∧ dart x b c := by
  rcases w with rfl|rfl|rfl <;> simp [dart]

def Turn (P : Nat → Point Rat) (c a b : Nat) := 0 < det (back P c a) (back P c b)

theorem wedge.turn (fine : Precision d p q L) (hx : x ∈ faces (Sequence.flags d))
    (w : wedge c x a b) : Turn (position d p q) c a b := by
  have pos := sketch_ccw fine ((face_iff _ _).mp hx)
  rcases w with rfl|rfl|rfl <;>
    simp only [sketch,Turn,position,back,det,sub,TriangleSemantics.orient] at pos ⊢ <;> grind only

theorem Turn.ne {P : Nat → Point Rat} (h : Turn P c a b) : c ≠ a ∧ c ≠ b := by
  unfold Turn back det sub at h
  constructor <;> intro e <;> subst c <;> grind only

theorem near_cone (fine : Precision d p q L) (hc : c < 2)
    (hx : x ∈ faces (Sequence.flags d)) (m : Column.corner x v) (ne : c ≠ v) :
    Cone c (back (position d p q) c v) := by
  have h := (Patch.coherent _).below _ ((face_iff _ _).mp hx) _ m
  rw [Column.size] at h
  have := Sequence.flags_count d
  exact cone fine hc (by omega) ne

theorem Pass.turn (fine : Precision d p q L) (hc : c < 2)
    (path : Pass (Sequence.flags d) c x y)
    (hx : x ∈ faces (Sequence.flags d)) (hy : y ∈ faces (Sequence.flags d))
    (wx : wedge c x a b) (wy : wedge c y u v) :
    b = u ∧ 3 ≤ b ∨ Turn (position d p q) c b u := by
  induction path generalizing a b u v with
  | @one x y i mbr _ e _ g =>
    have ⟨m,n⟩ := (wx.turn fine hx).ne
    have ⟨r,t⟩ := (wy.turn fine hy).ne
    have ib : i = b := by
      rcases wx with rfl|rfl|rfl <;> simp only [dart] at e <;> grind only
    have iu : i = u := by
      rcases wy with rfl|rfl|rfl <;> simp only [dart] at g <;> grind only
    exact .inl ⟨ib.symm.trans iu,ib ▸ (FanPath.source_simple _ c).2 _ mbr⟩
  | @trans x y z left right before after =>
    have dest {r t} (p : Pass (Sequence.flags d) c r t) :
        t ∈ faces (Sequence.flags d) ∧ Column.corner t c := by
      induction p with
      | one _ _ _ m e => exact ⟨m,(endpoints e).1⟩
      | trans _ _ _ j => exact j
    obtain ⟨mid,mc⟩ := dest left
    obtain ⟨r,t,wm⟩ := around mc
    have pos := wm.turn fine mid
    have cr := near_cone fine hc mid (endpoints wm.darts.1).2 pos.ne.1
    have ct := near_cone fine hc mid (endpoints wm.darts.2).1 pos.ne.2
    have cb := near_cone fine hc hx (endpoints wx.darts.2).1 (wx.turn fine hx).ne.2
    have cu := near_cone fine hc hy (endpoints wy.darts.1).2 (wy.turn fine hy).ne.1
    have first : Turn (position d p q) c b t := by
      rcases before hx mid wx wm with ⟨rfl,_⟩|h
      · exact pos
      · exact cb.trans cr ct h pos
    right
    rcases after mid hy wm wy with ⟨rfl,_⟩|h
    · exact first
    · exact cb.trans ct cu first h

end
end Bridge.Forward.Fan.Root
