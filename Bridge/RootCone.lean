import Bridge.RootShift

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

def back (P : Nat → Point Rat) (c v : Nat) := sub (P c) (P v)
def Box (x : Point Rat) := 1/4 ≤ x.1 ∧ x.1 ≤ 3/4 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1

theorem interior (fine : Precision d p q L) (hv : Here d v) : Box (position d p q v) := by
  obtain ⟨w,m,rfl⟩ := hv
  have plain (h : onColumn d w) : Box (position d p q (Sequence.num d w)) := by
    have mem : w ∈ column d := List.mem_filter.mpr ⟨m,h⟩
    rw [spine_pos fine mem]
    have := ordinate_positive (p:=p) fine mem
    unfold Box ExtraAngle.column
    grind only
  cases w with
  | Y l =>
    rw [position,Patch.decode,Patch.projection d fine _ m]
    obtain ⟨_,_,e⟩ := pair_in_column d l
    have hx := ordinate_positive fine (v:=.P l) (by rw [e]; simp)
    have hz := ordinate_positive fine (v:=.Q l) (by rw [e]; simp)
    let x := ordinate d p (.P l)
    let y := ordinate d p (.Q l)
    change Box (ExtraAngle.extra x y)
    have lim : 0 < x ∧ x ≤ 1/128 ∧ 0 < y ∧ y ≤ 1/128 := ⟨hx.1,hx.2,hz⟩
    have hi : (1-(x-y)/4)*(x+y) ≤ 2*(x+y) :=
      Rat.mul_le_mul_of_nonneg_right (by grind only) (by grind only)
    have lo : 0 ≤ (1-(x-y)/4)*(x+y) := Rat.mul_nonneg (by grind only) (by grind only)
    rw [Box,(ExtraAngle.projection _ _).1,(ExtraAngle.projection _ _).2]
    grind only
  | _ => exact plain rfl

def Cone (c : Nat) (r : Point Rat) :=
  -1 ≤ r.2 ∧ r.2 ≤ 0 ∧
    ((c = 0 ∧ -1 ≤ r.1 ∧ r.1 ≤ -1/4) ∨ (c = 1 ∧ 1/4 ≤ r.1 ∧ r.1 ≤ 1))

theorem cone (fine : Precision d p q L) (hc : c < 2)
    (m : v < 3 + Padded.count d) (ne : c ≠ v) :
    Cone c (back (position d p q) c v) := by
  have left : position d p q 0 = (0,0) := by rw [position,Chain.Patch.left]; rfl
  have right : position d p q 1 = (1,0) := by rw [position,Chain.Patch.right]; rfl
  have side : c = 0 ∨ c = 1 := by omega
  by_cases hv : v < 2
  · have e : c = 0 ∧ v = 1 ∨ c = 1 ∧ v = 0 := by omega
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [back,left,right] <;> unfold Cone sub <;> decide +kernel
  have box : Box (position d p q v) := by
    by_cases e : v = 2
    · subst v
      change Box (1/2,SectionC.SourcePlacement.rootY)
      unfold Box
      decide +kernel
    exact interior fine (here_iff.mpr (by omega))
  unfold Box at box
  rcases side with rfl|rfl
  · rw [back,left]; unfold Cone sub; grind only
  · rw [back,right]; unfold Cone sub; grind only

variable {U V W : Point Rat}
theorem Cone.dot_min (h : Cone c U) (g : Cone c V) : 1/16 ≤ dot U V := by
  have ht := Rat.mul_nonneg (show 0 ≤ -U.2 by have := h.2.1; grind only)
    (show 0 ≤ -V.2 by have := g.2.1; grind only)
  unfold dot
  rcases h.2.2 with ⟨e,_,hu⟩|⟨e,hu,_⟩
  · obtain ⟨_,_,hv⟩ := g.2.2.resolve_right (by grind only)
    have := Rat.mul_nonneg (show 0 ≤ -U.1-1/4 by grind only) (show 0 ≤ -V.1-1/4 by grind only)
    grind only
  · obtain ⟨_,hv,_⟩ := g.2.2.resolve_left (by grind only)
    have := Rat.mul_nonneg (show 0 ≤ U.1-1/4 by grind only) (show 0 ≤ V.1-1/4 by grind only)
    grind only

theorem Cone.trans (h : Cone c U) (g : Cone c V) (k : Cone c W)
    (m : 0 < det U V) (n : 0 < det V W) : 0 < det U W := by
  have eq : V.1*det U W = U.1*det V W + W.1*det U V := by unfold det; grind only
  unfold Cone at h g k
  apply Classical.byContradiction
  intro neg
  by_cases e : c = 0
  · have := Rat.mul_nonneg (show 0 ≤ -V.1 by grind only) (show 0 ≤ -det U W by grind only)
    have := Rat.mul_pos (show 0 < -U.1 by grind only) n
    have := Rat.mul_pos (show 0 < -W.1 by grind only) m
    grind only
  · have := Rat.mul_nonneg (show 0 ≤ V.1 by grind only) (show 0 ≤ -det U W by grind only)
    have := Rat.mul_pos (show 0 < U.1 by grind only) n
    have := Rat.mul_pos (show 0 < W.1 by grind only) m
    grind only

theorem Cone.norm (h : Cone c U) : n1 U ≤ 2 := by
  have ab (x : Rat) (m : -1 ≤ x) (l : x ≤ 1) : x.abs ≤ 1 := by
    by_cases yes : 0 ≤ x
    · rw [Rat.abs_of_nonneg yes]; exact l
    · rw [Rat.abs_of_nonpos (by grind only)]; grind only
  unfold Cone at h
  have := ab U.1 (by grind only) (by grind only)
  have := ab U.2 (by grind only) (by grind only)
  unfold n1
  grind only

end
end Bridge.Forward.Fan.Root
