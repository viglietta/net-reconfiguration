import Bridge.PatchShift

namespace Bridge.Forward.Fan
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity
open SectionI.Fib.Hol SingleCut Chain Chain.Cuts ColumnFaces
open Chain.Patch (dart)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 620000

variable {ι : Type} {d : Problem ι} {a b c t : Nat} {up : Bool} {l : ι × Bool}
  {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
  {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
  {p q L H C A k f : Nat} {mask : List Bool}
  (s : Scene I reg p q H C A k f mask)

theorem Mark.live (m : Mark d l up a b c t) :
    Here d a ∧ Here d t := by
  constructor
  · refine ⟨_,?_,m.anchor⟩
    rcases List.mem_cons.mp (Sequence.listed d (center d l up)) with h|h
    · cases up <;> contradiction
    rcases List.mem_cons.mp h with h|h
    · cases up <;> contradiction
    exact h
  · refine ⟨_,?_,m.leaf⟩
    rcases List.mem_cons.mp (Sequence.listed d (.Y l)) with h|h
    · contradiction
    rcases List.mem_cons.mp h with h|h
    · contradiction
    exact h

theorem signed_neg (u : Bool) (z : Rat) :
    (if u then -z else z) = -(if u then z else -z) := by cases u <;> simp

def signed (up : Bool) (r : Rat) := if up then r else -r

namespace Opening
variable {K : Nat → Nat → Prop} {fs : List Bool} (o : Opening K fs up a b c t)
include o

theorem small : s1 up a b t ∈ faces fs := ((o.star _).mpr (by simp [Group])).1
theorem big : s2 up a b ∈ faces fs := ((o.star _).mpr (by simp [Group])).1
theorem right : t1 up a c ∈ faces fs := ((o.star _).mpr (by simp [Group])).1
theorem mid : t2 up a c ∈ faces fs := ((o.star _).mpr (by simp [Group])).1
theorem near : t3 up a t ∈ faces fs := ((o.star _).mpr (by simp [Group])).1

theorem tip_boundary (sym : ∀ i j, K i j → K j i) : Boundary K fs [t] t a := by
  intro v hv x hx cx w cw ne off diff
  obtain rfl := List.mem_singleton.mp hv
  have m := (o.tip _).mp ⟨hx,cx⟩
  have e : w = b ∨ w = 0 := by
    cases up <;> simp [Tip,s1,t3,Column.corner] at m cw <;> grind only
  exact e.elim (fun h => sym _ _ (h.symm ▸ o.opposite)) (fun h => sym _ _ (h.symm ▸ o.brace))

theorem root_boundary (sym : ∀ i j, K i j → K j i) : Boundary K fs [a,t] a 1 := by
  intro v hv x hx cx w cw ne off diff
  rcases List.mem_cons.mp hv with rfl|h
  · have m := (o.star _).mp ⟨hx,cx⟩
    have e : w = b ∨ w = c ∨ w = 0 := by
      cases up <;> simp [Group,s1,s2,t1,t2,t3,Column.corner] at m cw off <;> grind only
    rcases e with rfl|rfl|rfl
    · exact o.partner
    · exact o.spine
    · exact sym _ _ o.left
  · obtain rfl := List.mem_singleton.mp h
    exact o.tip_boundary sym _ List.mem_cons_self _ hx cx _ cw ne
      (fun h => off (List.mem_cons_of_mem _ h)) (fun e => off (e.2.symm ▸ List.mem_cons_self))

end Opening

variable {j : Sum (Fin n) Bool × Bool} (fine : Precision I.problem p q L)
    (m : Mark I.problem j up a b c t)
    (o : Opening (reg.full.kept mask) (Sequence.flags I.problem) up a b c t)
include fine m o

theorem leaf_shift (E : Point Rat) :
    let P := position I.problem p q
    signed up (det E (sub (velocity s (t3 up a t) a) (velocity s (s1 up a b t) a))) =
      charge I.problem p q t * dot E (sub (P a) (P t)) := by
  intro P
  have ord := o.ord
  have nd : [t].Nodup := by simp
  have inside : ∀ v ∈ [t], Here I.problem v := by simpa using m.live.2
  have tail := o.tip_boundary (reg.full.sym _)
  have base {x y : Column.Triangle} := jump s (x:=x) (y:=y) fine [t] nd inside (v:=t) (w:=a) List.mem_cons_self
    (by simp; omega) tail
  cases up with
  | true =>
    have h := base o.near (by simp [t3,dart]) o.small (by simp [s1,dart]) E
    change det E _ = _
    simpa only [lsum,Rat.add_zero] using h
  | false =>
    have h := base o.small (by simp [s1,dart]) o.near (by simp [t3,dart]) E
    change -(det E _) = _
    rw [show ∀ u v : Point Rat, -(det E (sub u v)) = det E (sub v u) from
      by intros; unfold det sub; grind only]
    simpa only [lsum,Rat.add_zero] using h

theorem outer_shift (E : Point Rat) :
    let P := position I.problem p q
    signed up (det E (sub (velocity s (t1 up a c) 1) (velocity s (s2 up a b) 1))) =
      charge I.problem p q a * dot E (sub (P 1) (P a)) +
      charge I.problem p q t * dot E (sub (P 1) (P t)) := by
  intro P
  have ord := o.ord
  have nd : [a,t].Nodup := by simp; omega
  have inside : ∀ v ∈ [a,t], Here I.problem v := by simp [m.live.1,m.live.2]
  have tail := o.root_boundary (reg.full.sym _)
  have base {x y : Column.Triangle} := jump s (x:=x) (y:=y) fine [a,t] nd inside (v:=a) (w:=1) List.mem_cons_self
    (by simp; omega) tail
  cases up with
  | true =>
    have h := base o.right (by simp [t1,dart]) o.big (by simp [s2,dart]) E
    change det E _ = _
    simpa only [lsum,Rat.add_zero] using h
  | false =>
    have h := base o.big (by simp [s2,dart]) o.right (by simp [t1,dart]) E
    change -(det E _) = _
    rw [show ∀ u v : Point Rat, -(det E (sub u v)) = det E (sub v u) from
      by intros; unfold det sub; grind only]
    simpa only [lsum,Rat.add_zero] using h

end
end Bridge.Forward.Fan
