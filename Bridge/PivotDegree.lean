import Bridge.RowsFromFrame
import Bridge.LeafSite

namespace Bridge.Pivot
open SingleCut Spokes Plan RowSchedule
noncomputable section
open Classical
set_option maxHeartbeats 1800000
variable {ι J : Type} {s : Nat}

def touches (v : Vertex ι J s) (r : Row ι J s) : Bool :=
  decide (r.ends.1 = v ∨ r.ends.2 = v)

private theorem block (z : Site ι J) (u : Spine ι J s) (b : Stage ι J s) :
    let v : Vertex ι J s := Leaf.point z
    (b.rows u).countP (touches v) + (if b.tip.val = v then 1 else 0) ≤
      (if u.val = v then 1 else 0) + (if v ∈ b.verts then 5 else 0) := by
  cases z with
  | pair l p =>
    cases p <;> cases b <;>
      simp [touches,Stage.rows,Stage.verts,Stage.tip,Leaf.point,Row.ends,root,List.countP_cons] <;>
      grind only
  | ordinary j =>
    cases b <;>
      simp [touches,Stage.rows,Stage.verts,Stage.tip,Leaf.point,Row.ends,root,List.countP_cons] <;>
      grind only

private theorem spine (z : Site ι J) (u : Spine ι J s) (bs : List (Stage ι J s))
    (nd : (bs.flatMap Stage.verts).Nodup) :
    let v : Vertex ι J s := Leaf.point z
    (run u bs).countP (touches v) ≤
      (if u.val = v then 1 else 0) + (if v ∈ bs.flatMap Stage.verts then 5 else 0) := by
  induction bs generalizing u with
  | nil => simp [run]
  | cons b bs ih =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    have h := block z u b
    have g := ih b.tip nd.2.1
    simp only [run,List.countP_append,List.flatMap_cons,List.mem_append] at *
    have no : Leaf.point z ∈ b.verts → Leaf.point z ∈ bs.flatMap Stage.verts → False :=
      fun x y => nd.2.2 _ x _ y rfl
    grind only

theorem rows_degree (d : Problem ι) (z : Site ι (Slots.Item d.cnf)) :
    (rows d).countP (touches (Leaf.point z)) ≤ 5 := by
  have h := Sequence.full d
  rw [← verts d] at h
  have q := spine z ⟨.first,trivial⟩ (steps d) h.tail.tail.tail
  cases z with
  | pair l p =>
    cases p <;> simp only [rows, List.countP_cons, touches, Row.ends, Leaf.point] at q ⊢ <;>
      simp at q ⊢ <;> split at q <;> omega
  | ordinary =>
    simp only [rows,List.countP_cons,touches,Row.ends,Leaf.point] at q ⊢
    simp at q ⊢
    split at q <;> omega

end
end Bridge.Pivot
