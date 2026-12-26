import Geometric
import GraphPairs

namespace Bridge.NetReconfiguration
open SingleCut Complexity ConvexUnfolding Leaf NCLGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

abbrev integerCoordinatesAndAreas := Integral.IntegerMesh
abbrev twoMissingCuts {m : Nat} := @Metric.Adjust.Two m

def twoCutsEachWay (w : Word) : Prop :=
  ∃ (m : Nat) (mesh : Word) (a b : Masks.Mask m),
    w = Binary.instanceWord mesh a b ∧ integerCoordinatesAndAreas mesh ∧
    twoMissingCuts a b ∧ twoMissingCuts b a ∧
    Net Rat .strict mesh a ∧ Net Rat .strict mesh b

def PSPACECompleteOn (inputs : Word → Prop) (problem : Language) : Prop :=
  TapeSpace.InPSPACE problem ∧
  ∀ A : Language, TapeSpace.InPSPACE A → ∃ f : Word → Word, PolyTime f ∧
    ∀ w, inputs (f w) ∧ (A w ↔ problem (f w))

abbrev allExchanges (r : Rule) := Geometric.language Rat r
abbrev leafPivots (r : Rule) := Pivot.language false r
abbrev leafPivotsAtDegreeAtMostFive (r : Rule) := Pivot.language true r

theorem theorem_one (r : Rule) :
    PSPACECompleteOn twoCutsEachWay (allExchanges r) ∧
    PSPACECompleteOn twoCutsEachWay (leafPivots r) ∧
    PSPACECompleteOn twoCutsEachWay (leafPivotsAtDegreeAtMostFive r) := by
  have pivots (cap : Bool) : PSPACECompleteOn twoCutsEachWay (Pivot.language cap r) := by
    refine ⟨Pivot.membership cap r,?_⟩
    intro A h
    obtain ⟨f,t,e⟩ := Refinements.reduction A h
    exact ⟨f,t,fun w => ⟨(e w).1,((e w).2 r).2 cap⟩⟩
  refine ⟨?_,pivots false,pivots true⟩
  unfold allExchanges
  rw [Geometric.language_eq]
  refine ⟨membership r,?_⟩
  intro A h
  obtain ⟨f,t,e⟩ := Refinements.reduction A h
  exact ⟨f,t,fun w => ⟨(e w).1,((e w).2 r).1⟩⟩

variable {m : Nat} {a z : Masks.Mask m} {mesh : Word} {D : BinaryTarget.Data}

theorem one_missing_cut_each_way (r : Rule) (ha : Net Rat r mesh a) (hz : Net Rat r mesh z)
    (left : ∃ i, ∀ k, a k = true ∧ z k = false ↔ k = i)
    (right : ∃ j, ∀ k, z k = true ∧ a k = false ↔ k = j) :
    Geometric.Exchange Rat r mesh a z := by
  obtain ⟨i,p⟩ := left
  obtain ⟨j,q⟩ := right
  obtain ⟨u,v⟩ := (p i).mpr rfl
  obtain ⟨x,y⟩ := (q j).mpr rfl
  refine ⟨ha,hz,i,j,u,v,y,x,?_⟩
  intro k h g
  cases s : a k <;> cases t : z k
  · rfl
  · exact (g ((q k).mp ⟨t,s⟩)).elim
  · exact (h ((p k).mp ⟨s,t⟩)).elim
  · rfl

def shortest {α : Type} (R : α → α → Prop) (x y : α) (d : Nat) : Prop :=
  Path R x y d ∧ ∀ k, Path R x y k → d ≤ k

def sameMinimum (mesh : Word) (D : BinaryTarget.Data) (a z : Masks.Mask m) (d : Nat) : Prop :=
  ∀ r : Rule, shortest (Geometric.Exchange Rat r mesh) a z d ∧
    ∀ degreeBound : Bool, shortest (Pivot.PivotStep degreeBound r mesh D) a z d

private theorem minimum_of_budget {α : Type} {R : α → α → Prop} {x y : α} {d : Nat}
    (h : ∀ b, Within R x y b ↔ d ≤ b) : shortest R x y d := by
  have lo (k) (p : Path R x y k) := (h k).mp ⟨k,p,Nat.le_refl _⟩
  obtain ⟨k,p,le⟩ := (h d).mpr (Nat.le_refl _)
  exact ⟨Nat.le_antisymm le (lo k p) ▸ p,lo⟩

private theorem minimum_of_exact {d : Nat} (h : Exact mesh D a z (fun b => d ≤ b)) :
    sameMinimum mesh D a z d := by
  intro r
  refine ⟨?_,fun cap => minimum_of_budget (Refinements.pivot_distance h cap r)⟩
  rw [Geometric.exchange_eq]
  exact minimum_of_budget (h.between forget (Refinements.require r))

theorem theorem_two {n : Nat} (positive : 0 < n) :
    ∃ (m : Nat) (mesh : Word) (D : BinaryTarget.Data) (a z : Masks.Mask m),
      BinaryTarget.parse mesh = some D ∧ integerCoordinatesAndAreas mesh ∧
      D.faces.length ≤ 62110 + 156*n + 72*(n*(26*n+7)) ∧
      Net Rat .strict mesh a ∧ Net Rat .strict mesh z ∧
      twoMissingCuts a z ∧ twoMissingCuts z a ∧
      sameMinimum mesh D a z ((24*n+18)*2^n + 28) := by
  obtain ⟨m,w,d,x,y,_,g,l,r,f,h⟩ := Detour.measured positive
  exact ⟨m,w,d,x,y,h.parsed,g,f,h.start,h.finish,l,r,minimum_of_exact h⟩

private theorem unreachable {α : Type} {R : α → α → Prop} {x y : α}
    (no : ∀ b, ¬ Within R x y b) : ¬ Reach R x y := by
  intro h
  obtain ⟨b,p⟩ := Reach_to_walk h unitCost
  exact no b ⟨b,p,Nat.le_refl _⟩

theorem theorem_three (G : Graph) :
    ∃ (m : Nat) (mesh : Word) (D : BinaryTarget.Data) (N : GraphPairs.Orientation G → Masks.Mask m),
      BinaryTarget.parse mesh = some D ∧ integerCoordinatesAndAreas mesh ∧
      D.faces.length ≤ 62188 + 414*G.edges ∧
      ∀ x y, Marked.valid G.I.nodes x → Marked.valid G.I.nodes y →
        Net Rat .strict mesh (N x) ∧ Net Rat .strict mesh (N y) ∧
        (N x = N y → x = y) ∧
        (∀ d, shortest G.move x y d → sameMinimum mesh D (N x) (N y) (10*d)) ∧
        (¬Reach G.move x y → ∀ r : Rule, ¬Reach (Geometric.Exchange Rat r mesh) (N x) (N y)) := by
  obtain ⟨m,w,d,N,g,f,i,h⟩ := GraphPairs.tenfold G
  refine ⟨m,w,d,N,(h _ _ G.I.legal G.I.legal).parsed,g,f,?_⟩
  intro x y u v
  have e := h x y u v
  refine ⟨e.start,e.finish,i x y u v,?_,?_⟩
  · rintro l ⟨p,lo⟩
    apply minimum_of_exact
    apply e.reprice
    intro b
    constructor
    · rintro ⟨k,q,le⟩
      have := lo k q
      omega
    · exact fun le => ⟨l,p,le⟩
  · intro no r
    rw [Geometric.exchange_eq]
    apply unreachable
    intro b hit
    obtain ⟨k,q,_⟩ := (e.between forget (Refinements.require r) b).mp hit
    exact no q.reach

theorem marked_edge (G : Graph) :
    ∃ (m : Nat) (mesh : Word) (D : BinaryTarget.Data) (a z : Masks.Mask m),
      BinaryTarget.parse mesh = some D ∧ integerCoordinatesAndAreas mesh ∧
      D.faces.length ≤ max 5038 (1948 + 144*G.edges) ∧
      Net Rat .strict mesh a ∧ Net Rat .strict mesh z ∧
      twoMissingCuts a z ∧ twoMissingCuts z a ∧
      ∀ d, (∃ y, Path G.move G.I.start y d ∧ y G.I.marked ≠ G.I.start G.I.marked) →
        (∀ y k, Path G.move G.I.start y k → y G.I.marked ≠ G.I.start G.I.marked → d ≤ k) →
        sameMinimum mesh D a z (20*d+28) := by
  obtain ⟨m,w,D,a,z,_,g,l,r,_,f,h⟩ := SizeGraph.graph_distance_size G
  refine ⟨m,w,D,a,z,h.parsed,g,f,h.start,h.finish,l,r,?_⟩
  rintro d ⟨y,p,v⟩ lo
  apply minimum_of_exact
  apply h.reprice
  intro b
  constructor
  · rintro ⟨x,k,q,ne,le⟩
    have := lo x k q ne
    omega
  · exact fun le => ⟨y,d,p,v,le⟩

theorem disconnected :
    ∃ w, twoCutsEachWay w ∧ ∀ r, ¬ allExchanges r w := by
  have no : ¬ Geometric.language Rat .weak [] := by
    rintro ⟨bits,M,x,y,_,e,_⟩
    have h := congrArg Binary.unpack e
    rw [Binary.instanceWord,Binary.unpack_encode] at h
    change none = some (bits,Binary.endpoint bits x,Binary.endpoint bits y) at h
    cases h
  obtain ⟨f,_,h⟩ := Refinements.reduction _ (Geometric.complete Rat .weak).1
  refine ⟨f [],(h []).1,fun r => ?_⟩
  unfold allExchanges
  rw [Geometric.language_eq]
  exact mt ((h []).2 r).1.mpr no

private theorem square_le_pow (t : Nat) (ht : 4 ≤ t) : t*t ≤ 2^t := by
  induction ht with
  | refl => decide
  | @step t hi ih =>
    have pos : 1 ≤ t := Nat.le_trans (by decide : 1 ≤ 4) hi
    have z := Nat.mul_le_mul_left t hi
    rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]
    omega

theorem no_polynomial_bound (C degree : Nat) :
    ∃ (m : Nat) (mesh : Word) (D : BinaryTarget.Data) (a z : Masks.Mask m) (d : Nat),
      BinaryTarget.parse mesh = some D ∧ integerCoordinatesAndAreas mesh ∧
      Net Rat .strict mesh a ∧ Net Rat .strict mesh z ∧
      twoMissingCuts a z ∧ twoMissingCuts z a ∧ sameMinimum mesh D a z d ∧
      C * (D.faces.length + 1)^degree < d := by
  let t := C + 20*degree + 5
  let n := 2^t
  have sq : t*t ≤ n := square_le_pow t (by unfold t; omega)
  have large : 1 ≤ n := Nat.one_le_two_pow
  obtain ⟨m,w,D,a,z,p,g,f,u,v,l,r,h⟩ := theorem_two (n:=n) large
  refine ⟨m,w,D,a,z,_,p,g,u,v,l,r,h,?_⟩
  have small : D.faces.length+1 ≤ 2^(16+t+t) := by
    rw [Nat.pow_add,Nat.pow_add,show 2^16 = 65536 by decide]
    change D.faces.length+1 ≤ 65536*n*n
    have mono := Nat.mul_le_mul_left n large
    simp only [Nat.mul_add,Nat.mul_assoc, Nat.mul_left_comm n 26 n] at f ⊢
    omega
  have price : C ≤ 2^t := by
    have u := Nat.mul_le_mul_left t (show 1 ≤ t by unfold t; omega)
    change C ≤ n
    unfold t at u sq
    omega
  have exp : t + (16+t+t)*degree ≤ n := by
    have a := Nat.mul_le_mul_right degree (show 16+t+t ≤ t*18 by unfold t; omega)
    have b := Nat.mul_le_mul_left t (show 1+18*degree ≤ t by unfold t; omega)
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc] at b
    omega
  have val := Nat.mul_le_mul price (Nat.pow_le_pow_left small degree)
  rw [←Nat.pow_mul,←Nat.pow_add] at val
  have low := Nat.le_trans val (Nat.pow_le_pow_right (by decide : 0 < 2) exp)
  have big := Nat.mul_le_mul_right (2^n) (show 1 ≤ 24*n+18 by omega)
  omega

def missingCommon (a z x : Masks.Mask m) :=
  ((List.finRange m).filter (fun i => a i && z i && !x i)).length

private def flipAt (i : Fin m) (a : Masks.Mask m) : Masks.Mask m :=
  fun j => if j = i then !a j else a j

private def nearby (a : Masks.Mask m) : Nat → List (Masks.Mask m)
  | 0 => [a]
  | k+1 => nearby a k ++ (List.finRange m).flatMap (fun i => (nearby a k).map (flipAt i))

private theorem nearby_size (k : Nat) : (nearby a k).length = (m+1)^k := by
  induction k with
  | zero => simp [nearby]
  | succ k ih =>
    have eq (l : List (Fin m)) :
        (l.flatMap fun i => (nearby a k).map (flipAt i)).length = l.length * (m+1)^k := by
      induction l with
      | nil => simp
      | cons j t h => simp only [List.flatMap_cons,List.length_append,List.length_map,ih,h,
          List.length_cons,Nat.succ_mul]; omega
    rw [nearby,List.length_append,ih,eq,List.length_finRange,Nat.pow_succ,
      Nat.mul_comm ((m+1)^k),Nat.succ_mul]
    omega

private theorem cover (xs : List (Fin m)) (k : Nat) (h : xs.length ≤ k)
    (e : ∀ i, a i ≠ z i → i ∈ xs) : z ∈ nearby a k := by
  induction k generalizing xs z with
  | zero =>
    have no : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have eq : a = z := by
      funext i
      apply Classical.byContradiction
      intro ne
      have := e i ne
      simp [no] at this
    simp [nearby,eq]
  | succ k ih =>
    rw [nearby,List.mem_append]
    cases xs with
    | nil => exact .inl (ih [] (by simp) e)
    | cons i xs =>
      have le : xs.length ≤ k := by simp at h; omega
      by_cases same : a i = z i
      · apply Or.inl
        apply ih xs le
        intro j ne
        exact (List.mem_cons.mp (e j ne)).resolve_left (fun h => ne (h.symm ▸ same))
      · apply Or.inr
        refine List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨flipAt i z,?_,?_⟩⟩
        · apply ih xs le
          intro j ne
          by_cases hj : j = i
          · subst j
            cases l : a i <;> cases r : z i <;> simp [l,r,flipAt] at same ne
          · exact (List.mem_cons.mp (e j (by simpa [flipAt,hj] using ne))).resolve_left hj
        · funext j; by_cases hj : j = i <;> simp [flipAt,hj]

private theorem close_count (x : Masks.Mask m) (l : List (Fin m)) :
    (l.filter (fun i => a i != x i)).length + (l.map fun i => !x i).count true ≤
      2*((l.filter (fun i => a i && z i && !x i)).length +
         (l.filter (fun i => a i && !z i)).length) + (l.map fun i => !a i).count true := by
  induction l with
  | nil => simp
  | cons i l ih =>
    cases p : a i <;> cases q : z i <;> cases r : x i <;>
      simp [p,q,r] <;> omega

private theorem few (h : twoMissingCuts a z) (first : Net Rat .strict mesh a)
    {x : Masks.Mask m} (net : Net Rat .weak mesh x) (k : Nat) (small : missingCommon a z x ≤ k) :
    x ∈ nearby a (2*(k+2)) := by
  obtain ⟨M,p,_,left,_⟩ := first
  obtain ⟨N,q,_,right,_⟩ := net
  have eq := Option.some.inj (p.symm.trans q)
  subst N
  obtain ⟨i,j,_,lost⟩ := h
  have sub : (List.finRange m).filter (fun r => a r && !z r) ⊆ [i,j] := by
    intro r hr
    have v := (List.mem_filter.mp hr).2
    simp at v
    simpa using (lost r).mp v
  have nod : ((List.finRange m).filter (fun r => a r && !z r)).Nodup := (List.nodup_finRange m).filter _
  have two := nod.length_le_of_subset sub
  have price := close_count (a:=a) (z:=z) x (List.finRange m)
  have same (y : Masks.Mask m) : (List.finRange m).map (fun i => !y i) = hinges y := by
    apply List.ext_getElem
    · simp
    intro r _ _
    simp [hinges]
  rw [same,same] at price
  apply cover ((List.finRange m).filter (fun i => a i != x i))
  · change _ ≤ 2 at two
    unfold missingCommon at small
    omega
  · intro r ne
    exact List.mem_filter.mpr ⟨List.mem_finRange _,by simpa⟩

theorem many_common_cuts (k : Nat) :
    ∃ (m : Nat) (mesh : Word) (D : BinaryTarget.Data) (a z : Masks.Mask m),
      BinaryTarget.parse mesh = some D ∧ integerCoordinatesAndAreas mesh ∧
      twoMissingCuts a z ∧ twoMissingCuts z a ∧ Net Rat .strict mesh a ∧ Net Rat .strict mesh z ∧
      Reach (Pivot.PivotStep true .strict mesh D) a z ∧
      ¬ Reach (fun x y => Geometric.Exchange Rat .weak mesh x y ∧ missingCommon a z x ≤ k) a z := by
  let u := 2*(k+2)
  obtain ⟨m,w,D,a,z,d,parse,g,first,last,left,r,all,high⟩ := no_polynomial_bound (3^u) u
  obtain ⟨lo,_⟩ := all .weak
  refine ⟨m,w,D,a,z,parse,g,left,r,first,last,((all .strict).2 true).1.reach,?_⟩
  intro p
  obtain ⟨xs,q,nd⟩ := SingleCut.Space.simple p
  have run {x y : Masks.Mask m} {ys : List (Masks.Mask m)}
      (t : SingleCut.Space.Trace
        (fun x y => Geometric.Exchange Rat .weak w x y ∧ missingCommon a z x ≤ k) x y ys) :
      Path (Geometric.Exchange Rat .weak w) x y ys.length ∧ ys ⊆ nearby a u := by
    induction t with
    | stop => exact ⟨.refl _,List.nil_subset _⟩
    | @cons x y z' l e _ ih =>
      constructor
      · rw [List.length_cons,Nat.add_comm]
        exact .step e.1 ih.1
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|hm
        · exact few left first e.1.1 k e.2
        · exact ih.2 hm
  obtain ⟨path,sub⟩ := run q
  have size := nd.length_le_of_subset sub
  rw [nearby_size] at size
  have low := lo.2 _ path
  obtain ⟨M,h,b,_⟩ := first
  rw [BinaryTarget.parseMesh,parse] at h
  have le := (BinaryTarget.meshFromData_bounds D M h).2
  rw [←Nat.mul_pow] at high
  have max := Nat.pow_le_pow_left (show m+1 ≤ 3*(D.faces.length+1) by omega) u
  omega

end
end Bridge.NetReconfiguration
