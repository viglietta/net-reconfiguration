import Bridge.PatchBounds

namespace Bridge.Forward.Fan
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI.PropW SingleCut Chain Chain.Cuts ColumnFaces
open SectionJ.Canonical
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 650000

variable {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
  {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
  {p q H C A k f : Nat} {mask : List Bool}
  (s : Scene I reg p q H C A k f mask)
  {x y : Column.Triangle} {a b : Nat}

theorem corner_label (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (hx : x ∈ faces (Sequence.flags I.problem)) (i : Fin 3) :
    Column.corner x (GuardOrder.label D (index D x) i) := by
  obtain ⟨o,ord⟩ := reorders reg
  have eq := (ord _ ((face_iff _ _).mp hx)).2 ((o x).inverse.index i)
  rw [inverse_index] at eq
  unfold index
  rw [eq]
  rcases fin3_cases ((o x).inverse.index i) with h|h|h
  · rw [h]; exact .inl rfl
  · rw [h]; exact .inr (.inl rfl)
  · rw [h]; exact .inr (.inr rfl)

theorem location (hx : x ∈ faces (Sequence.flags I.problem)) (c : Column.corner x a) :
    corner (s.reference (index D x)) (home D (index D x) a) = position I.problem p q a := by
  have h := placed_column reg s.route s.frame (index D x)
    (List.mem_map.mpr ⟨_,hx,rfl⟩) (home D (index D x) a)
  rw [read reg hx c] at h
  exact h.trans (restore s hx c)

theorem unpack (hx : x ∈ faces (Sequence.flags I.problem)) (i : Fin 3) :
    ∃ v, Column.corner x v ∧ corner (s.reference (index D x)) i = position I.problem p q v ∧
      s.speed (index D x) i = velocity s x v := by
  let v := GuardOrder.label D (index D x) i
  have h := corner_label reg hx i
  have eq : home D (index D x) v = i := home_read reg.mesh (bound reg hx) rfl
  have l := location s hx h
  rw [eq] at l
  refine ⟨v,h,l,?_⟩
  rw [velocity,eq]

theorem steady (hx : x ∈ faces (Sequence.flags I.problem)) (hy : y ∈ faces (Sequence.flags I.problem))
    (E : Point Rat) (norm : n1 E ≤ 128)
    (left : ∀ v, Column.corner x v → v ≠ a →
      det E (sub (position I.problem p q v) (position I.problem p q a)) < -err s)
    (right : ∀ v, Column.corner y v → v ≠ a →
      err s < det E (sub (position I.problem p q v) (position I.problem p q a)))
    (gap : err s < det E (sub (velocity s y a) (velocity s x a))) :
    Drawing.Apart (s.actual (index D x)) (s.actual (index D y)) := by
  apply s.fixed_axis (bound reg hx) (bound reg hy) E
  intro i j
  obtain ⟨v,hv,lv,sv⟩ := unpack s hx i
  obtain ⟨w,hw,lw,sw⟩ := unpack s hy j
  rw [lv,lw,sv,sw]
  by_cases va : v = a
  · subst v
    by_cases wa : w = a
    · subst w
      exact .inr ⟨by unfold SectionI.PropW.side det sub; grind only,
        by have := s.tie_cost E norm; unfold err at gap; grind only⟩
    · left
      have := right _ hw wa
      have c : _ ≤ err s := s.static_cost E norm
      unfold SectionI.PropW.side
      grind only
  have neg := left _ hv va
  have c : _ ≤ err s := s.static_cost E norm
  left
  by_cases wa : w = a
  · subst w
    unfold SectionI.PropW.side
    unfold det sub at neg ⊢
    grind only
  · have pos := right _ hw wa
    have ep : 0 ≤ err s := Rat.le_trans (Rat.mul_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (n1_nonneg _))
        (Rat.le_of_lt s.bound.pos)) s.bound.rad) c
    unfold SectionI.PropW.side
    unfold det sub at neg pos ⊢
    grind only

private theorem along (P V : Nat → Point Rat) (u v i j : Nat)
    (hi : i=u ∨ i=v) (hj : j=u ∨ j=v) (W : Point Rat) :
    det (sub (P v) (P u)) (sub (P j) (P i)) = 0 ∧
      det (sub (V v) (V u)) (sub (P j) (P i)) +
        det (sub (P v) (P u)) (sub W (V i)) =
          det (sub (P v) (P u)) (sub W (V j)) := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    unfold det sub <;> grind only

theorem swivel (hx : x ∈ faces (Sequence.flags I.problem)) (hy : y ∈ faces (Sequence.flags I.problem))
    (ha : Column.corner x a) (hb : Column.corner x b)
    (E : Point Rat) (axis : E = sub (position I.problem p q b) (position I.problem p q a))
    (left : ∀ v, Column.corner x v → v ≠ a → v ≠ b →
      det E (sub (position I.problem p q v) (position I.problem p q a)) < -err s)
    (right : ∀ v, Column.corner y v → v ≠ a → v ≠ b →
      err s < det E (sub (position I.problem p q v) (position I.problem p q a)))
    (gap : ∀ v, v = a ∨ v = b → err s < det E (sub (velocity s y v) (velocity s x v))) :
    Drawing.Apart (s.actual (index D x)) (s.actual (index D y)) := by
  let P := position I.problem p q
  apply s.moving_edge (bound reg hx) (bound reg hy)
    (home D (index D x) a) (home D (index D x) b)
  intro i j
  obtain ⟨v,hv,lv,sv⟩ := unpack s hx i
  obtain ⟨w,hw,lw,sw⟩ := unpack s hy j
  unfold wMovingValue wMovingDerivative
  rw [location s hx ha,location s hx hb,lv,lw,sv,sw]
  have zero (z : Nat) (hz : z = a ∨ z = b) : det E (sub (P z) (P a)) = 0 := by
    rw [axis]; rcases hz with rfl|rfl <;> unfold P det sub <;> grind only
  have diff : det (sub (P b) (P a)) (sub (P w) (P v)) =
      det E (sub (P w) (P a)) - det E (sub (P v) (P a)) := by
    rw [axis]; unfold P det sub; grind only
  by_cases l : v = a ∨ v = b
  · by_cases r : w = a ∨ w = b
    · right
      have h := along P (velocity s x) a b v w l r (velocity s y w)
      refine ⟨h.1,?_⟩
      have g := gap w r
      rw [axis,← h.2] at g
      exact g
    · left
      have pos : err s < det E (sub (P w) (P a)) :=
        right _ hw (fun e => r (.inl e)) (fun e => r (.inr e))
      rw [zero _ l,show ∀ x : Rat, x-0 = x by intro x; grind only] at diff
      exact diff.symm ▸ pos
  · left
    have neg : det E (sub (P v) (P a)) < -err s :=
      left _ hv (fun e => l (.inl e)) (fun e => l (.inr e))
    have ep : 0 ≤ err s := by
      unfold err CornerBounds.loss
      exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide)
        (Rat.le_of_lt s.bound.pos)) s.bound.rad) s.bound.rad
    have pos : 0 ≤ det E (sub (P w) (P a)) := by
      by_cases r : w = a ∨ w = b
      · rw [zero _ r]; exact Rat.le_refl
      · have h : err s < det E (sub (P w) (P a)) :=
          right _ hw (fun e => r (.inl e)) (fun e => r (.inr e))
        grind only
    change err s < det (sub (P b) (P a)) (sub (P w) (P v))
    rw [diff]
    grind only

theorem rolling (hx : x ∈ faces (Sequence.flags I.problem)) (hy : y ∈ faces (Sequence.flags I.problem))
    (ha : Column.corner x a) (hb : Column.corner x b)
    (E : Point Rat) (axis : E = sub (position I.problem p q b) (position I.problem p q a) ∨
      E = sub (position I.problem p q a) (position I.problem p q b))
    (left : ∀ v, Column.corner x v → v ≠ a → v ≠ b →
      det E (sub (position I.problem p q v) (position I.problem p q a)) < -err s)
    (right : ∀ v, Column.corner y v → v ≠ a → v ≠ b →
      err s < det E (sub (position I.problem p q v) (position I.problem p q a)))
    (gap : ∀ v, v = a ∨ v = b → err s < det E (sub (velocity s y v) (velocity s x v))) :
    Drawing.Apart (s.actual (index D x)) (s.actual (index D y)) := by
  rcases axis with e|e
  · exact swivel s hx hy ha hb E e left right gap
  let P := position I.problem p q
  have eq (v : Nat) : det E (sub (P v) (P b)) = det E (sub (P v) (P a)) := by
    rw [e]; unfold P det sub; grind only
  refine swivel s hx hy hb ha E e ?_ ?_ (fun v h => gap v h.symm)
  · intro v m ne nb
    rw [eq]
    exact left _ m nb ne
  · intro v m ne nb
    rw [eq]
    exact right _ m nb ne

end
end Bridge.Forward.Fan
