import Bridge.LeafCost

namespace Bridge.Metric
open SingleCut SingleCut.Slots SingleCut.Marked Leaf

private theorem radius (n : Nat) (u v : Nat → Bool) :
    tally n u ≤ tally n v + hamming (List.range n) u v := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally_succ,tally_succ,List.range_succ]
    unfold hamming at *
    cases hu : u n <;> cases hv : v n <;> simp [hu,hv] <;> omega

theorem nested (n a b : Nat) :
    let u := fun k => decide (k < a)
    let v := fun k => decide (k < b)
    hamming (List.range n) u v =
      (tally n u - tally n v) + (tally n v - tally n u) := by
  dsimp only
  rw [tally_prefix,tally_prefix]
  induction n with
  | zero => simp [hamming]
  | succ n ih =>
    rw [List.range_succ]
    unfold hamming at *
    rw [List.countP_append, List.countP_cons, List.countP_nil]
    by_cases ha : n < a <;> by_cases hb : n < b <;> simp [ha,hb,ih,Nat.min_def] <;> grind

private theorem smaller {n a b : Nat} {u v : Nat → Bool}
    (p : tally n u = tally n (fun k => decide (k < a)))
    (q : tally n v = tally n (fun k => decide (k < b))) :
    hamming (List.range n) (fun k => decide (k < a)) (fun k => decide (k < b)) ≤
      hamming (List.range n) u v := by
  rw [nested,← p,← q]
  have left := radius n u v
  have right := radius n v u
  have eq : hamming (List.range n) v u = hamming (List.range n) u v := by
    unfold hamming
    congr 1
    funext k
    cases u k <;> cases v k <;> rfl
  omega

theorem splitH {ι : Type} (C : Clause ι) (F : CNF ι) (u v : Nat × Nat → Bool) :
    hamming (labels (C::F)) u v =
      hamming (List.range (C.length-1)) (fun i => u (0,i)) (fun i => v (0,i)) +
      hamming (labels F) (fun p => u (shift p)) (fun p => v (shift p)) := by
  simp [hamming, labels, List.countP_map, Function.comp_def]

private theorem minRaw {ι : Type} (F : CNF ι) (a b : Clause ι → Nat)
    (width : ∀ C ∈ F, C.length ≤ 5) (u v : Nat × Nat → Bool)
    (hu : raw (labels F) u = raw (labels F) (prefixRaw (F.map a)))
    (hv : raw (labels F) v = raw (labels F) (prefixRaw (F.map b))) :
    hamming (labels F) (prefixRaw (F.map a)) (prefixRaw (F.map b)) ≤
    hamming (labels F) u v := by
  induction F generalizing u v with
  | nil => exact Nat.le_refl _
  | cons C F ih =>
    have wc := width C (by simp)
    have sm (j : Nat → Bool) := Nat.lt_of_le_of_lt (tally_le (C.length-1) j) (by omega : C.length-1 < 16)
    rw [raw_cons,raw_cons] at hu hv
    obtain ⟨p,r⟩ := Digits.peel (sm _) (sm _) hu
    obtain ⟨q,s⟩ := Digits.peel (sm _) (sm _) hv
    rw [splitH,splitH]
    exact Nat.add_le_add (smaller (a := a C) (b := b C) p q)
      (ih (fun D h => width D (by simp [h])) _ _ r s)

theorem minHamming {ι : Type} {d : Problem ι} {x y : ι → Bool}
    {u v : Item d.cnf → Bool}
    (hu : selected u = selected (d.switches x))
    (hv : selected v = selected (d.switches y)) :
    hamming (items d.cnf) (d.switches x) (d.switches y) ≤ hamming (items d.cnf) u v := by
  let lift (j : Item d.cnf → Bool) (p : Nat × Nat) :=
    if h : p ∈ labels d.cnf then j ⟨p,h⟩ else false
  have same (j : Item d.cnf → Bool) : j = (fun p => lift j p.val) := by
    funext p
    simp [lift,p.property]
  have dist (f g : Nat × Nat → Bool) :
      hamming (items d.cnf) (fun p => f p.val) (fun p => g p.val) =
      hamming (labels d.cnf) f g := by
    have h := congrArg (fun l => hamming l f g) (List.attach_map_subtype_val (labels d.cnf))
    simpa only [hamming, items, List.countP_map, Function.comp_def] using h
  unfold Problem.switches prefixBits Digits.slackFor at *
  rw [same u,selected_raw,selected_raw] at hu
  rw [same v,selected_raw,selected_raw] at hv
  rw [same u,same v,dist,dist]
  exact minRaw _ _ _ d.width _ _ hu hv

end Bridge.Metric
