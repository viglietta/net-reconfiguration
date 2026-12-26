import Bridge.PatchOpening
import Bridge.PatchMargins
import Bridge.EmitReserve

namespace Bridge.Forward.Fan
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity
open SectionC SectionC.DyadicBounds SectionC.SourceReferenceGradients
open SectionI.PropW SingleCut Chain Chain.Cuts
open Bridge.ExtraAngle (flip dir Margins)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 500000

variable {ι : Type} {d : Problem ι} {a b c t : Nat} {up : Bool} {l : ι × Bool}
  {p q L : Nat}

def rel (P : Nat → Point Rat) (up : Bool) (a v : Nat) := flip up (sub (P v) (P a))

structure Rays (P : Nat → Point Rat) (up : Bool) (a b c t : Nat) (δ r : Rat) : Prop where
  left : rel P up a 0 = ExtraAngle.left r
  right : rel P up a 1 = ExtraAngle.right r
  partner : rel P up a b = ExtraAngle.below δ
  other : rel P up a c = ExtraAngle.above δ
  angle : Margins r δ (rel P up a t)
  lo : -1/128 ≤ r
  hi : r ≤ 1/128

theorem ordinate_positive (fine : Precision d p q L) {v : Padded.Point d}
    (h : v ∈ column d) : 0 < ordinate d p v ∧ ordinate d p v ≤ 1/128 := by
  have low (x : Sample) (cs : List Sample) (ord : YOrder x cs) : 0 < x.1 := by
    induction cs generalizing x with
    | nil => exact ord
    | cons a cs ih => have := ih a ord.2; have := ord.1; grind only
  obtain ⟨a,x,cs,_,hx,ord,_⟩ := Patch.read d fine v h
  refine ⟨hx ▸ low x cs ord.2,?_⟩
  have pos : 0 ≤ (Chain.index d v:Rat)*radius p := Rat.mul_nonneg Rat.natCast_nonneg
    (radius_nonneg _)
  have tiny : SourcePlacement.centerY ≤ 1/128 := by decide +kernel
  unfold ordinate
  grind only

theorem spine_pos (fine : Precision d p q L) {v : Padded.Point d} (h : v ∈ column d) :
    position d p q (Sequence.num d v) = ExtraAngle.column (ordinate d p v) := by
  rw [position,Patch.decode,Patch.on_column d v h]
  change ExtraAngle.column (Patch.source d p q v).1 = _
  rw [Patch.on_line d fine v h]

theorem rays (fine : Precision d p q L) (m : Mark d l up a b c t) :
    ∃ r, Rays (position d p q) up a b c t (radius p) r := by
  let P := position d p q
  let x := ordinate d p (.P l)
  let z := ordinate d p (.Q l)
  have gap : x-z = radius p := split_gap d l
  have ord : 0 < z ∧ z < x ∧ x ≤ 1/128 := by
    obtain ⟨_,_,e⟩ := pair_in_column d l
    have hz : 0 < z := (ordinate_positive fine (v:=.Q l) (by rw [e]; simp)).1
    have hx : x ≤ 1/128 := (ordinate_positive fine (v:=.P l) (by rw [e]; simp)).2
    have := radius_pos p
    grind only
  have split (v : Bool) : P (Sequence.num d (center d l v)) =
      ExtraAngle.column (if v then x else z) := by
    obtain ⟨_,_,e⟩ := pair_in_column d l
    cases v
    · exact spine_pos fine (v:=.Q l) (by rw [e]; simp)
    · exact spine_pos fine (v:=.P l) (by rw [e]; simp)
  have pa := split up
  have pb := split (!up)
  rw [m.anchor] at pa
  rw [m.pair] at pb
  have pt : P t = ExtraAngle.extra x z := by
    rw [← m.leaf]
    have mem : Plan.Vertex.Y l ∈ Sequence.order d := by
      rcases List.mem_cons.mp (Sequence.listed d (.Y l)) with h|h
      · contradiction
      rcases List.mem_cons.mp h with h|h
      · contradiction
      exact h
    unfold P position
    rw [Patch.decode,Patch.projection d fine _ mem]
    rfl
  obtain ⟨v,hv,nv,ov⟩ := m.next
  have pc : P c = ExtraAngle.column (ordinate d p v) := nv ▸ spine_pos fine hv
  have left : P 0 = (0,0) := by unfold P position; rw [Chain.Patch.left]; rfl
  have right : P 1 = (1,0) := by unfold P position; rw [Chain.Patch.right]; rfl
  refine ⟨if up then -x else z,?_⟩
  change Rays P _ _ _ _ _ _ _
  constructor
  · rw [rel,left,pa]; cases up <;>
      simp [ExtraAngle.flip,sub,ExtraAngle.left,ExtraAngle.column] <;> grind
  · rw [rel,right,pa]; cases up <;>
      simp [ExtraAngle.flip,sub,ExtraAngle.right,ExtraAngle.column] <;> grind
  · rw [rel,pb,pa]; cases up <;>
      simp [ExtraAngle.flip,sub,ExtraAngle.below,ExtraAngle.column] <;> grind
  · rw [rel,pc,pa]
    cases up <;> simp [ExtraAngle.flip,sub,ExtraAngle.above,ExtraAngle.column] at ov ⊢
    all_goals simp only [x,z,ordinate,ov,Rat.natCast_add,Rat.natCast_ofNat] <;> grind
  · rw [rel,pt,pa,← gap]; exact ExtraAngle.local_margins x z up ord.1 ord.2.1 ord.2.2
  · split <;> grind
  · split <;> grind

theorem charge_min (fine : Precision d p q L) (h : Here d a) :
    unit d/4 ≤ charge d p q a := by
  obtain ⟨v,mem,rfl⟩ := h
  rw [charge_at mem rfl]
  have q2 : 2 ≤ q := by have := fine.scale; omega
  obtain ⟨pos,low,hi⟩ := pointwise d fine.two fine.fine q2 v mem
  have weight : 1 ≤ (Padded.w d v:Rat) := by
    have yes : 0 < Padded.w d v := by
      apply Nat.pos_of_ne_zero
      intro zero
      simp [wanted,zero] at hi
      grind only
    exact_mod_cast (show 1 ≤ Padded.w d v from yes)
  have small : radius q ≤ 1/4 := Rat.le_trans (radius_mono 2 q q2) (by decide +kernel)
  have w := Rat.mul_le_mul_of_nonneg_right weight (Rat.le_of_lt (unit_pos d))
  have := Rat.mul_le_mul_of_nonneg_left w (by grind : 0 ≤ 1-3*radius q)
  have := Rat.mul_le_mul_of_nonneg_right small (Rat.le_of_lt (unit_pos d))
  unfold wanted at low
  grind

end
end Bridge.Forward.Fan
