import Bridge.PatchAxes

namespace Bridge.Forward.Fan
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity
open SectionC.DyadicBounds SectionI.PropW SingleCut Chain Chain.Cuts ColumnFaces
open ExtraAngle (dir clockwise diagonal between)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 650000

private theorem norm_diag (up : Bool) {r : Rat} (lo : -1/128 ≤ r) (hi : r ≤ 1/128) :
    n1 (dir up (diagonal r)) ≤ 128 := by
  let h := dir up (diagonal r)
  have tiny (z : Rat) (hx : z = h.1 ∨ z = h.2) : z.abs ≤ 1 := by
    apply abs_le_of <;> rcases hx with rfl|rfl <;> cases up <;>
      simp [h,dir,diagonal,ExtraAngle.add,ExtraAngle.J,ExtraAngle.right] <;> grind
  change h.1.abs+h.2.abs ≤ 128
  have := tiny _ (.inl rfl)
  have := tiny _ (.inr rfl)
  grind

private theorem basis {P : Nat → Point Rat} {up : Bool} {a b c u : Nat} {δ r : Rat}
    (z : Rays P up a b c u δ r) :
    dir up (ExtraAngle.right r) = sub (P 1) (P a) ∨
    dir up (ExtraAngle.right r) = sub (P a) (P 1) := by
  rw [← z.right]
  cases up
  · right
    simp [rel,ExtraAngle.flip,dir,sub]; grind only
  · exact .inl rfl

variable {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
  {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
  {p q L H C A k f : Nat} {mask : List Bool}
  (s : Scene I reg p q H C A k f mask)
  {a b c u : Nat} {up : Bool} {l : Sum (Fin n) Bool × Bool}
  (pr : p ≤ f) (fine : Precision I.problem p q L)
  (m : Mark I.problem l up a b c u)
  (o : Opening (reg.full.kept mask) (Sequence.flags I.problem) up a b c u)
  {x y : Column.Triangle} {r : Rat}

abbrev result (x y : Column.Triangle) :=
  Drawing.Apart (s.actual (index D x)) (s.actual (index D y))

include pr fine m o

private theorem first (E : Point Rat)
    (neg : ExtraAngle.dot E (rel (position I.problem p q) up a u) < -radius p/64) :
    err s < det (dir up E) (sub (velocity s (t3 up a u) a) (velocity s (s1 up a b u) a)) := by
  rw [shift s fine m o E]
  apply speed_gap s pr fine m.live.2
  grind

private theorem fixed (hx : x ∈ faces (Sequence.flags I.problem))
    (hy : y ∈ faces (Sequence.flags I.problem))
    (sx : Same D M mask a (s1 up a b u) x)
    (ty : Same D M mask a y (t3 up a u))
    (E : Point Rat) (norm : n1 (dir up E) ≤ 128)
    (neg : ExtraAngle.dot E (rel (position I.problem p q) up a u) < -radius p/64)
    (left : ∀ v, Column.corner x v → v ≠ a →
      ExtraAngle.det E (rel (position I.problem p q) up a v) < -radius p/64)
    (right : ∀ v, Column.corner y v → v ≠ a →
      radius p/64 < ExtraAngle.det E (rel (position I.problem p q) up a v)) :
    result s x y := by
  have lim := spacing s pr fine
  apply steady s hx hy _ norm (a:=a)
  · intro v hv ne
    rw [rotate]
    have := left v hv ne
    grind
  · intro v hv ne
    rw [rotate]
    have := right v hv ne
    grind only
  · rw [ty.velocity_eq s,← sx.velocity_eq s]
    exact first s pr fine m o E neg

variable (z : Rays (position I.problem p q) up a b c u (radius p) r)
include z

theorem s1_t1 : result s (s1 up a b u) (t1 up a c) := by
  obtain ⟨a0,a1,a2,a3,a4⟩ := z.angle.s1t1
  refine fixed s pr fine m o o.small o.right (.refl _) (o.r reg) clockwise
    (by cases up <;> decide +kernel) a0 ?_ ?_
  · intro v hv ne
    have e : v = u ∨ v = b := by cases up <;> simp [s1,Column.corner] at hv <;> grind only
    rcases e with rfl|rfl
    · exact a1
    · rw [z.partner]; exact a2
  · intro v hv ne
    have e : v = 1 ∨ v = c := by cases up <;> simp [t1,Column.corner] at hv <;> grind only
    rcases e with rfl|rfl
    · rw [z.right]; exact a3
    · rw [z.other]; exact a4

theorem to_middle (xside : x = s1 up a b u ∨ x = s2 up a b) :
    result s x (t2 up a c) := by
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := z.angle.bothT2
  have hx : x ∈ faces (Sequence.flags I.problem) := by
    rcases xside with rfl|rfl
    · exact o.small
    · exact o.big
  have sx : Same D M mask a (s1 up a b u) x := by
    rcases xside with rfl|rfl
    · exact .refl _
    · exact o.s reg
  refine fixed s pr fine m o hx o.mid sx (o.l reg) (diagonal r)
    (norm_diag up z.lo z.hi) a0 ?_ ?_
  · intro v hv ne
    have e : v = u ∨ v = b ∨ v = 1 := by
      rcases xside with rfl|rfl <;> cases up <;> simp [s1,s2,Column.corner] at hv <;> grind only
    rcases e with rfl|rfl|rfl
    · exact a1
    · rw [z.partner]; exact a2
    · rw [z.right]; exact a3
  · intro v hv ne
    have e : v = c ∨ v = 0 := by cases up <;> simp [t2,Column.corner] at hv <;> grind only
    rcases e with rfl|rfl
    · rw [z.other]; exact a4
    · rw [z.left]; exact a5

theorem s2_t3 : result s (s2 up a b) (t3 up a u) := by
  obtain ⟨a0,a1,a2,a3,a4⟩ := z.angle.s2t3
  let E : Point Rat := (-between.1,-between.2)
  have flip (v : Point Rat) : ExtraAngle.det E v = -ExtraAngle.det between v := by
    simp only [ExtraAngle.det,E]; grind only
  have neg : ExtraAngle.dot E (rel (position I.problem p q) up a u) < -radius p/64 := by
    simp only [ExtraAngle.dot,E] at a0 ⊢
    grind
  refine fixed s pr fine m o o.big o.near (o.s reg) (.refl _) E
    (by unfold E; cases up <;> decide +kernel) neg ?_ ?_
  · intro v hv ne
    rw [flip]
    have e : v = b ∨ v = 1 := by cases up <;> simp [s2,Column.corner] at hv <;> grind only
    rcases e with rfl|rfl
    · rw [z.partner]; grind
    · rw [z.right]; grind
  · intro v hv ne
    rw [flip]
    have e : v = 0 ∨ v = u := by cases up <;> simp [t3,Column.corner] at hv <;> grind only
    rcases e with rfl|rfl
    · rw [z.left]; grind
    · grind

theorem s2_t1 : result s (s2 up a b) (t1 up a c) := by
  obtain ⟨a0,a1,a2⟩ := z.angle.s2t1
  have lim := spacing s pr fine
  refine rolling s o.big o.right (a:=a) (b:=1) (by cases up <;> simp [s2,Column.corner])
    (by cases up <;> simp [s2,Column.corner]) _ (basis z) ?_ ?_ ?_
  · intro v hv ne nr
    have eq : v = b := by cases up <;> simp [s2,Column.corner] at hv <;> grind only
    rw [eq,rotate,z.partner]
    grind
  · intro v hv ne nr
    have eq : v = c := by cases up <;> simp [t1,Column.corner] at hv <;> grind only
    rw [eq,rotate,z.other]
    grind only
  · intro v hv
    rcases hv with rfl|rfl
    · rw [(o.r reg).velocity_eq s,← (o.s reg).velocity_eq s]
      exact first s pr fine m o _ a0
    · exact root_speed s pr fine m o z

theorem cross (h : Cross up a b c u x y) : result s x y := by
  rcases h with ⟨sx,rfl|rfl|rfl,ne⟩
  · rcases sx with rfl|rfl
    · exact s1_t1 s pr fine m o z
    · exact s2_t1 s pr fine m o z
  · exact to_middle s pr fine m o z sx
  · rcases sx with rfl|rfl
    · exact (ne ⟨rfl,rfl⟩).elim
    · exact s2_t3 s pr fine m o z

end
end Bridge.Forward.Fan
