import Bridge.RowSchedule
import Bridge.FlagEdges

namespace Bridge.RowSchedule
open SingleCut Plan Padded Sequence
open Bridge.FlagEdges Bridge.InsertedEdges
noncomputable section
variable {ι : Type} (d : Problem ι)

def key (r : Entry d) : Edge :=
  match r with
  | .outside _ => (2,3)
  | r => sorted (num d r.ends.1) (num d r.ends.2)

theorem key_inside {r : Entry d} (h : r.inside) :
    key d r = sorted (num d r.ends.1) (num d r.ends.2) := by
  cases r <;> first | rfl | contradiction

theorem key_outside {r : Entry d} (h : ¬ r.inside) : key d r = (2,3) := by
  cases r <;> first | rfl | exact False.elim (h trivial)

def Aligned : Nat → List (Point d) → Prop
  | _, [] => True
  | k, v::vs => num d v = k ∧ Aligned (k+1) vs

private theorem suffix (xs vs : List (Point d))
    (h : names d = xs ++ vs) (large : 2 ≤ xs.length) :
    Aligned d (xs.length+1) vs := by
  induction vs generalizing xs with
  | nil => trivial
  | cons v vs ih =>
    rw [Aligned]
    constructor
    · have mem : xs.length < (names d).length := by simp [h]
      have atIndex : (names d)[xs.length] = v := by simp [h]
      have r := onto d xs.length mem
      rw [atIndex] at r
      unfold num
      simp [r,Nat.not_lt.mpr large]
    · have tail : names d = (xs ++ [v]) ++ vs := by simp [h]
      have idx := ih (xs ++ [v]) tail (by simp; omega)
      simpa using idx

theorem aligned : Aligned d 4 ((steps d).flatMap Stage.verts) := by
  have eq : names d = [.left,.right,.first] ++ (steps d).flatMap Stage.verts := by
    rw [names,← verts]
    rfl
  exact suffix d _ _ eq (by simp)

private theorem rev_sorted {a b : Nat} (p : a < b) : sorted b a = (a,b) :=
  (pair_iff.mp (show Hinge.Pair b a a b from Or.inr ⟨rfl,rfl⟩)).trans (sorted_eq p)

theorem run_keys (gs : List (Step d)) (u : Spine ι (Slots.Item d.cnf) (s d))
    (k : Nat) (old : num d u.val < k) (large : 3 ≤ k)
    (agree : Aligned d k (gs.flatMap Stage.verts)) :
    (run u gs).map (key d) =
      series (num d u.val) k (gs.flatMap Stage.flags) := by
  have h0 : 0 < k := by omega
  have h1 : 1 < k := by omega
  induction gs generalizing u k with
  | nil => rfl
  | cons v gs ih =>
    rw [List.flatMap_cons] at agree
    rw [run,List.flatMap_cons,List.map_append]
    cases v with
    | pair l =>
      obtain ⟨p,q,y,tail⟩ := agree
      rw [ih _ (k+1+1+1) (by simp [Stage.tip,q]) (by omega) tail (by omega) (by omega)]
      have h01 : 0 < k+1 := by omega
      have h11 : 1 < k+1 := by omega
      have h02 : 0 < k+1+1 := by omega
      have h12 : k < k+1+1 := by omega
      have hnext : k < k+1 := by omega
      have hlast : k+1 < k+1+1 := by omega
      simp [Stage.rows,Stage.flags,Stage.tip,key,Row.ends,Plan.root,Sequence.left,Sequence.right,
        p,q,y,sorted_eq old,sorted_eq hnext,rev_sorted h0,rev_sorted h1,rev_sorted h01,
        rev_sorted h11,rev_sorted h02,rev_sorted h12,rev_sorted hlast,series,block,triple]
    | pad i | item j | last =>
      obtain ⟨x,tail⟩ := agree
      rw [ih _ (k+1) (by simp [Stage.tip,x]) (by omega) tail (by omega) (by omega)]
      simp [Stage.rows,Stage.flags,Stage.tip,key,Row.ends,Plan.root,Sequence.left,Sequence.right,
        x,sorted_eq old,sorted_eq h0,rev_sorted h0,rev_sorted h1,series,block,triple]

theorem keys : (rows d).map (key d) = edges (Sequence.flags d) := by
  have eq := run_keys d (steps d) ⟨.first,trivial⟩ 4
    (by simp [Sequence.first]) (by decide) (aligned d)
  rw [rows,List.map_cons,List.map_cons,List.map_cons,eq,flags]
  simp [key,Row.ends,Sequence.first,Sequence.left,Sequence.right,edges,triple,sorted]

theorem unique_keys : ((rows d).map (key d)).Nodup := by
  rw [keys]
  exact distinct _

end
end Bridge.RowSchedule
