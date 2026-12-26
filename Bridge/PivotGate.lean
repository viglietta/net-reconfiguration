import Bridge.PivotScan
import Bridge.PivotSearch

namespace Bridge.Pivot.Scan
open Complexity SingleCut ConvexUnfolding GateInit Emit
open SectionE.RegisteredPairMaps TargetRuntime.BinaryArithmetic
open SectionF.RegisteredListFold (encodeList)
open SectionG.EdgeLabelSort (edgeVal)
open BinaryTarget (Data edgeLabels faceLabels)
set_option maxHeartbeats 220000

def before : Pick := fun a _ => a
def after : Pick := fun _ b => b
def common : Pick := fun a b => a && b
def total : Pick := fun _ _ => true

def check (restricted : Bool) (w : Word) : Bool :=
  decide (collect before w = [true]) && decide (collect after w = [true]) &&
  decide (collect common w = []) &&
  (!restricted || decide ((collect total w).drop 5 = []))

theorem check_poly (restricted : Bool) : PolyTime (fun w => [check restricted w]) := by
  have h := bool_poly (· && ·) (bool_poly (· && ·)
    (bool_poly (· && ·) (eq_poly (collect_poly before) (const_poly [true]))
      (eq_poly (collect_poly after) (const_poly [true])))
    (eq_poly (collect_poly common) (const_poly [])))
    (bool_poly (· || ·) (const_poly [!restricted])
      (eq_poly (drop_poly (collect_poly total) (const_poly (ones 5))) (const_poly [])))
  refine polyTime_congr (fun z => ?_) h
  simp [check]

def eligible {m : Nat} (r : Bool) (d : Data) (v : Nat) (e : Fin m) :=
  (r = true → small m d v) ∧ actual d v e

variable {m : Nat} {d : Data} {ws : List Word}
  (labels : ws.map edgeVal = edgeLabels (faceLabels d)) (len : ws.length = m)
  {x y : Masks.Mask m} {a b : Word}
  (hx : ∀ i : Fin m, a[i.val]? = some (!(x i))) (hy : ∀ i : Fin m, b[i.val]? = some (!(y i)))

theorem hit (v : Nat) (f : Pick) (i : Fin m) :
    i ∈ hits f d v x y ↔ actual d v i ∧ f (x i) (y i) = true := by
  simp [hits,incidence]

theorem one (v : Nat) (f : Pick) :
    (hits f d v x y).length = 1 ↔
    ∃ i, ∀ e : Fin m, actual d v e ∧ f (x e) (y e) = true ↔ e = i := by
  rw [List.length_eq_one_iff]
  apply exists_congr
  intro i
  have nd : (hits f d v x y).Nodup := (List.nodup_finRange _).filter _
  constructor
  · intro h e
    rw [← hit (x:=x) (y:=y) v f e,h,List.mem_singleton]
  · intro eq
    have p := (List.perm_ext_iff_of_nodup nd (show [i].Nodup by simp)).mpr
      fun e => by rw [hit,eq,List.mem_singleton]
    obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp (show (hits f d v x y).length = 1 from p.length_eq)
    have hj' : j = i := (eq j).mp ((hit v f j).mp (by simp [hj]))
    rwa [hj'] at hj

theorem size_iff (v : Nat) :
    (hits total d v x y).length ≤ 5 ↔ small m d v := by
  constructor
  · intro h es nd all
    exact Nat.le_trans (nd.length_le_of_subset (l₂ := hits total d v x y)
      fun i hi => (hit _ _ _).mpr ⟨all i hi,rfl⟩) h
  · intro h
    exact h _ ((List.nodup_finRange _).filter _) fun i hi => ((hit _ _ _).mp hi).1

theorem ones_eq (i j : Nat) : ones i = ones j ↔ i = j := by
  constructor
  · intro h
    simpa using congrArg List.length h
  · exact congrArg _

include labels len hx hy in
theorem check_spec (r : Bool) (v : Word) :
    check r (pairWords (input ws a b) v) = true ↔
      ∃ i j, i ≠ j ∧ Leaf.Sole (eligible r d) (value v) x i ∧
        Leaf.Sole (eligible r d) (value v) y j := by
  have one' (i : Nat) : ones i = [true] ↔ i = 1 := ones_eq i 1
  have zero (i : Nat) : ones i = [] ↔ i = 0 := ones_eq i 0
  have limited (i : Nat) : (ones i).drop 5 = [] ↔ i ≤ 5 := by
    rw [← List.length_eq_zero_iff,List.length_drop,ones_length]
    omega
  have disjoint : (hits common d (value v) x y).length = 0 ↔
      ∀ i, actual d (value v) i → x i = true → y i = true → False := by
    simp only [List.length_eq_zero_iff,List.eq_nil_iff_forall_not_mem,hit,common,Bool.and_eq_true]
    grind only
  simp only [check,collect_spec labels len hx hy, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_true_eq,one',zero,limited,disjoint,size_iff,one,
    before,after,Leaf.Sole,eligible]
  constructor
  · rintro ⟨⟨⟨⟨i,h⟩,⟨j,g⟩⟩,no⟩,bound⟩
    refine ⟨i,j,?_,?_,?_⟩
    · rintro rfl
      exact no i ((h i).mpr rfl).1 ((h i).mpr rfl).2 ((g i).mpr rfl).2
    · intro e
      rw [← h e]
      grind only
    · intro e
      rw [← g e]
      grind only
  · rintro ⟨i,j,ne,h,g⟩
    have ok := ((h i).mpr rfl).1.1
    refine ⟨⟨⟨⟨i,?_⟩,⟨j,?_⟩⟩,?_⟩,?_⟩
    · intro e
      rw [← h e]
      grind only
    · intro e
      rw [← g e]
      grind only
    · intro e a' b' c'
      exact ne (((h e).mp ⟨⟨ok,a'⟩,b'⟩).symm.trans ((g e).mp ⟨⟨ok,a'⟩,c'⟩))
    · cases r <;> simp_all

end Bridge.Pivot.Scan
