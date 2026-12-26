import Bridge.MetricSlack
import SingleCut.Main

namespace Bridge.Leaf
open SingleCut SingleCut.Slots SingleCut.Marked
variable {ι : Type} [DecidableEq ι]

def occ (C : Clause ι) (i : ι) (b : Bool) : Nat :=
  C.countP fun l => decide (l.1 = i) && (l.2 == b)

def imbalance (i : ι) (C : Clause ι) : Nat :=
  (occ C i true - occ C i false) + (occ C i false - occ C i true)

def charge (F : CNF ι) (i : ι) : Nat := 6 + (F.map (imbalance i)).sum

variable {x y : ι → Bool} {i : ι}

private theorem balance (C : Clause ι) (same : ∀ j, j ≠ i → x j = y j) :
    Digits.count (fun l => x l.1 = l.2) C + occ C i (y i) =
      Digits.count (fun l => y l.1 = l.2) C + occ C i (x i) := by
  induction C with
  | nil => rfl
  | cons l C ih =>
    obtain ⟨j,b⟩ := l
    unfold Digits.count occ at *
    rw [List.filter_cons, List.filter_cons, List.countP_cons, List.countP_cons]
    by_cases e : j = i
    · subst j
      cases hx : x i <;> cases hy : y i <;> cases b <;> simp [hx,hy] at * <;> omega
    · by_cases eq : y j = b <;> simp [same j e, e, eq] at * <;> omega

private theorem changed_bits {C : Clause ι}
    (hx : ∃ l ∈ C, x l.1 = l.2) (hy : ∃ l ∈ C, y l.1 = l.2)
    (diff : x i ≠ y i) (same : ∀ j, j ≠ i → x j = y j) :
    let u := C.length - Digits.count (fun l => x l.1 = l.2) C
    let v := C.length - Digits.count (fun l => y l.1 = l.2) C
    hamming (List.range (C.length-1)) (fun k => decide (k < u)) (fun k => decide (k < v))
      = imbalance i C := by
  have eq := balance C same
  have lx := Digits.count_le (fun l => x l.1 = l.2) C
  have ly := Digits.count_le (fun l => y l.1 = l.2) C
  have px := (Digits.count_pos _ C).mpr hx
  have py := (Digits.count_pos _ C).mpr hy
  dsimp only
  rw [Metric.nested]
  rw [tally_prefix,tally_prefix]
  unfold imbalance
  cases ex : x i <;> cases ey : y i <;> simp only [ex,ey] at diff eq <;> first | exact (diff rfl).elim | omega

private theorem charge_raw {F : CNF ι} (hx : models F x) (hy : models F y)
    (diff : x i ≠ y i) (same : ∀ j, j ≠ i → x j = y j) :
    hamming (labels F) (prefixRaw (Digits.slackFor (fun l => x l.1 = l.2) F))
      (prefixRaw (Digits.slackFor (fun l => y l.1 = l.2) F)) =
    (F.map (imbalance i)).sum := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    rw [models_cons] at hx hy
    rw [Metric.splitH, List.map_cons, List.sum_cons]
    exact congr (congrArg Nat.add (changed_bits hx.1 hy.1 diff same)) (ih hx.2 hy.2)

theorem cost_eq_charge (d : Problem ι) (hx : models d.cnf x) (hy : models d.cnf y)
    (diff : x i ≠ y i) (same : ∀ j, j ≠ i → x j = y j) :
    cost d x y = charge d.cnf i := by
  have dist (f g : Nat × Nat → Bool) :
      hamming (items d.cnf) (fun p => f p.val) (fun p => g p.val) =
      hamming (labels d.cnf) f g := by
    have h := congrArg (fun l => hamming l f g) (List.attach_map_subtype_val (labels d.cnf))
    simpa only [hamming, items, List.countP_map, Function.comp_def] using h
  unfold cost Problem.switches prefixBits charge
  rw [dist, charge_raw hx hy diff same]

end Bridge.Leaf
