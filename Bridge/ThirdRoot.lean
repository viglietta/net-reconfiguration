import Bridge.Obstruction
import Bridge.Inverse

namespace Bridge.ThirdRoot

open ConvexUnfolding.MaskAdapter ConvexUnfolding.SectionI.H1Cert SingleCut
open Bridge.Column

private theorem survives {f : Triangle} (top : corner f 2) (flags : List Bool)
    (d : Disk) (g : Good d) (present : d.faces f) : (flags.foldl link d).faces f := by
  induction flags generalizing d with
  | nil => exact present
  | cons split flags ih =>
    apply ih (link d split) (link_good g split)
    obtain ⟨_, lo, hi, _⟩ := g
    have notBottom : f ≠ (0,1,d.last) := by
      intro eq
      rw [eq] at top
      simp only [corner] at top
      omega
    have notSide : f ≠ (d.last,0,d.next) := by
      intro eq
      rw [eq] at top
      simp only [corner] at top
      omega
    cases split with
    | false => exact .inl ⟨present, notBottom⟩
    | true => exact .inl ⟨.inl ⟨present, notBottom⟩, notSide⟩

theorem interior (flags : List Bool) : Dual.IntEdge corner (build flags).faces 2 3 := by
  have right : first.faces (1,2,3) := .inr (.inr (.inl rfl))
  have left : first.faces (2,0,3) := .inr (.inr (.inr rfl))
  exact ⟨by decide, (1,2,3), (2,0,3),
    survives (by simp [corner]) flags first first_good right,
    survives (by simp [corner]) flags first first_good left,
    by decide, by simp [corner], by simp [corner], by simp [corner], by simp [corner]⟩

variable {M : Mesh}

abbrev graph (F : Frame M) (h : List Bool) :=
  Root.Cut corner (build F.flags).faces (F.index.kept h)

variable {F : Frame M} {h : List Bool}

theorem reaches (removed : ¬ F.index.kept h 2 3) : Reach (graph F h) 3 2 :=
  .single ⟨Dual.ie_symm (interior F.flags), fun back => removed (F.index.sym h _ _ back)⟩

theorem ownsThree (lock : F.Locked h) (removed : ¬ F.index.kept h 2 3) :
    Reach (graph F h) 3 2 ∧ ¬ Reach (graph F h) 3 0 ∧ ¬ Reach (graph F h) 3 1 := by
  have out : Reach (graph F h) 2 3 := .single ⟨interior F.flags, removed⟩
  have sep := (rooted F.flags (F.index.sym h) lock.conn lock.forest).separated
  exact ⟨reaches removed,
    fun walk => (by decide : (2 : Nat) ≠ 0) (sep 2 0 (by decide) (by decide) (out.trans walk)),
    fun walk => (by decide : (2 : Nat) ≠ 1) (sep 2 1 (by decide) (by decide) (out.trans walk))⟩

theorem mass_ge (removed : ¬ F.index.kept h 2 3) (vs : List Nat) (w : Nat → Nat)
    (mem : 3 ∈ vs) : w 3 ≤ mass vs w (fun i => Reach (graph F h) i 2) := by
  have gain := mass.gain (P := fun _ => False) (Q := fun i => Reach (graph F h) i 2)
    (w := w) (fun _ p => p.elim) mem (fun p => p) (reaches removed)
  exact Nat.le_trans (Nat.le_add_left _ _) gain

end Bridge.ThirdRoot
