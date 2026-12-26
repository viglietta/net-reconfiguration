import Bridge.ChainBranches

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity
open SectionI.Fib SectionI.Fib.Hol SectionC.DyadicBounds
open Patch ColumnFaces SingleCut RootCut RootSources
open Classical
noncomputable section
variable {ι : Type} {d : Problem ι} {m : Nat} {D : BinaryTarget.Data} {M : Mesh}
    {p q L : Nat} {mask : List Bool} {t : Table}

theorem part_add (g : Sample) (xs ys : List Nat) : g.part (xs++ys) = g.part xs + g.part ys := by
  unfold Sample.part
  rw [List.map_append]
  induction xs with
  | nil => simp [Rat.zero_add]
  | cons x xs ih => rw [List.map_cons,List.cons_append,List.sum_cons,ih,List.sum_cons,Rat.add_assoc]

private theorem lsum_map (xs : List Nat) (f : Nat → Rat) : lsum xs f = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [lsum_cons,ih,List.map_cons,List.sum_cons]

variable (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (route : RouteValid M mask (traversal M mask)) (fine : Precision d p q L)
    (rows : Padded.Labels d m) (test : Masks.Mask m → Bool)

include reg route fine

theorem branch_cap (a : Local d D M mask p q t) (S : List Nat) (c y : Nat) :
    let g := sample d D M mask p q t S c y
    lsum (branch reg rows test mask c) g.κ ≤ 3*radius 600 := by
  intro g
  rw [lsum_map,branch,List.map_map]
  exact (Chain.subset d rows test fine (load reg mask c) (g.κ ∘ Sequence.num d)
    (fun v h _ => (matched reg route fine a S c y v (listed d rows test h)).1)).2.2

theorem positive_projection (a : Local d D M mask p q t) (S : List Nat) (c y : Nat)
    (dist : 1/32 ≤ RootSources.dist (sample d D M mask p q t S c y))
    (length : sq (sample d D M mask p q t S c y).axis < 32)
    {v : Nat} (h : Here d v) :
    let g := sample d D M mask p q t S c y
    0 < g.κ v ∧ 0 < g.proj v := by
  intro g
  obtain ⟨u,mem,rfl⟩ := h
  obtain ⟨mass,position⟩ := matched reg route fine a S c y u mem
  constructor
  · rw [mass]
    exact (pointwise d fine.two fine.fine (by have := fine.scale; omega) _ mem).1
  have near : dx g (Sequence.num d u)*dx g (Sequence.num d u) +
      dy g (Sequence.num d u)*dy g (Sequence.num d u) ≤ radius q*radius q := by
    unfold dx dy
    rw [position]
    exact distance d fine u
  have len : g.axis.1*g.axis.1 + g.axis.2*g.axis.2 ≤ 256 :=
    Rat.le_trans (Rat.le_of_lt length) (by decide +kernel)
  have proj := RootMargin.axis (d:=RootSources.dist g) (radius_nonneg q) len near
  rw [← project] at proj
  have tiny := radius_mono 10 q (by have := fine.scale; omega)
  rw [show radius 10 = 1/1024 by decide +kernel] at tiny
  change 1/32 ≤ RootSources.dist g at dist
  grind

theorem part_nonpos (a : Local d D M mask p q t) (S : List Nat) (c y : Nat)
    (dist : 1/32 ≤ RootSources.dist (sample d D M mask p q t S c y))
    (length : sq (sample d D M mask p q t S c y).axis < 32)
    (xs : List Nat) (inside : ∀ v ∈ xs, Here d v) :
    (sample d D M mask p q t S c y).part xs ≤ 0 := by
  let g := sample d D M mask p q t S c y
  change g.part xs ≤ 0
  induction xs with
  | nil => exact Rat.le_refl
  | cons v vs ih =>
    have tail := ih (fun w hw => inside w (List.mem_cons_of_mem _ hw))
    obtain ⟨u,z⟩ := positive_projection reg route fine a S c y dist length (inside v List.mem_cons_self)
    have term : g.part [v] ≤ 0 := by
      have pos : 0 < g.κ v * g.proj v := Rat.mul_pos u z
      simp only [Sample.part,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
      unfold Sample.proj dot sub at pos
      unfold dot sub
      grind only
    rw [← List.singleton_append,part_add]
    grind only

theorem with_third (a : Local d D M mask p q t)
    (H : Nat → Rat) {y : Nat} (hy : y ∈ G4.candidates 2) (outer : List Nat)
    (yes : Reach (forest reg mask) 3 2)
    (chartEq : chart d H t = t)
    (hit : AtCut M mask (unit d)
      (sample d D M mask p q t (outer ++ branch reg rows test mask 2) 2 (fixed d y)))
    (upper : let g := sample d D M mask p q t (outer ++ branch reg rows test mask 2) 2 (fixed d y)
      g.part outer ≤ ((Padded.h d : Rat)*unit d + unit d/64)*g.proj 3) :
    ChainRoots.Top (mesh:=M) d p q mask := by
  let xs := branch reg rows test mask 2
  let S := outer ++ xs
  let g := sample d D M mask p q t S 2 (fixed d y)
  have pos := projection d p q D M mask t H S (Or.inr (Or.inr rfl)) hy
  rw [chartEq] at pos
  have good : 1/16 < RootSources.dist g ∧ g.proj 3 = RootSources.dist g ∧
      sq g.axis ≠ 0 ∧ sq g.axis < 32 := pos
  have mem : 3 ∈ xs := branch_third reg rows test yes
  have perm : S.Perm ((outer ++ xs.erase 3) ++ [3]) := by
    rw [List.append_assoc]
    exact (List.perm_cons_erase mem |>.trans (List.perm_append_comm (l₁:=[3]) (l₂:=xs.erase 3))).append_left outer
  apply top reg route fine a hit perm (by change 1/16 ≤ g.proj 3; grind only)
  have tail := part_nonpos reg route fine a S 2 (fixed d y) (by
    change 1/32 ≤ RootSources.dist g; grind) good.2.2.2 (xs.erase 3)
    (fun v hv => ((branch_mem reg rows test _ _ _).mp (List.mem_of_mem_erase hv)).1)
  change g.part (outer ++ xs.erase 3) ≤ ((Padded.h d : Rat)*unit d + unit d/64)*g.proj 3
  change g.part outer ≤ ((Padded.h d : Rat)*unit d + unit d/64)*g.proj 3 at upper
  change g.part (xs.erase 3) ≤ 0 at tail
  rw [part_add]
  grind only

end
end Bridge.Chain.Cuts
