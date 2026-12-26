module

public import ConvexUnfolding.Nets.Heights.CoeffHeight
public import ConvexUnfolding.Nets.Exterior.CrossAssembly
public import ConvexUnfolding.Polyhedron.Generator.FixedGuardConstruction

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The Lean row compiler: Python `heights_at`, `compile_diagonal_rows`, `all_exterior_rows`

Module `ConvexUnfolding.Nets.Heights.RowCompiler`,
namespace `ConvexUnfolding.SectionI.Ext`.

This module is built **on X's definitions** (`ConvexUnfolding.Nets.Exterior.CrossAssembly`: the flat
reflection layout `layoutOf`, `selectedHinges`, the nominal field `propagate`/`fieldAt`/`capS`,
`sourcePhases`, `classifyPair`, `Row`, `nuC`, `circumC`) and does not duplicate them.

* `activeBirths` = Python `ExteriorBlueprint.births` (vertex, parents, barycentrics of the 136
  active births), read from the inherited Lean plan: `(plan.take 136)` with
  `coefficientAt coefficients`. Script check (the reference program,
  the generated data): equal to the production Python list on all 136 births as
  (vertex, {(parent, β)}) (guard 1 lists the same pairs in a swapped order); base reliefs equal
  `ρ_U · template`.
* `heightsAt Hh R` = Python `heights_at(reliefs)`: the reference heights with the 136 birth
  heights recomputed in order, `h_v = Σ β_i h_{p_i} + R_j`.
* `nominalValue P Hh nu O N e q k` = Python `nominal_values(...)[q][k]`: literally the
  `value` let-binding of X's `x1Of` (same bridges, phases, offsets, propagation), with the
  heights `Hh` as a parameter. (Suggested refactor for X: define `x1Of` through it.)
* `stateContacts`, `stateRows` = Python `cross_contacts` + `compile_diagonal_rows` for one
  state: for every A face `f` and B face `g` (Python order: A outer, B inner), the rows of
  `classifyPair`; each row's constant is its value at reliefs `0`, coefficient `a_j` is
  `(P(e_j)+P(-e_j))/2 - P(0)` (exactly Python's 273 evaluations).
  States with an `.overlap` contact contribute no rows (Python `continue`).
* `preliminaryRows x` = Python `all_exterior_rows(ExteriorBlueprint(preliminary))`: the
  concatenation over all 2697-bit masks accepted by `ExteriorDecode.decode` (X proved
  it equal to Python `decode`). **This is a definition only; it is never evaluated** (a forbidden
  enumeration). Mask order differs from Python's free-bit order; heights are maxima, so the
  order is irrelevant.
* `pyH x` = Python `stream_coefficient_bound(...)['coefficient_height']`, in Lean.

Proved: `coeffHeight_dominates_pyH` — if every row of every decoded state satisfies the
per-row bound `StateRowBound`, then `pyH x ≤ coeffHeight x` and every expanded coefficient of
`preliminaryRows x` has `Height (coeffHeight x)`. `StateRowBound` itself is **not** proved
.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionC.HistoryPlan (coefficientAt)
open ConvexUnfolding.SectionC.FixedGuardData (plan coefficients)

/-! ## 1. Births and `heights_at` -/

/-- Python `ExteriorBlueprint.births` without the relief: `(vertex, parents, β)`. -/
def activeBirths : List (Nat × (Nat × Nat × Nat) × (Rat × Rat × Rat)) :=
  (plan.take 136).map fun r =>
    let c := coefficientAt coefficients r.coefficient r.swap
    (r.address.vertex, r.address.parent, (c.b0, c.b1, c.b2))

/-- One birth of `heights_at`: `h_v := β0 h_{p0} + β1 h_{p1} + β2 h_{p2} + r`. -/
def birthStep (H : Nat → Rat) (b : Nat × (Nat × Nat × Nat) × (Rat × Rat × Rat)) (r : Rat) :
    Nat → Rat :=
  fun w => if w=b.1 then b.2.2.1*H b.2.1.1+b.2.2.2.1*H b.2.1.2.1+b.2.2.2.2*H b.2.1.2.2+r else H w

/-- Python `heights_at(reliefs)` on the reference heights `Hh`, reliefs `R j` (`j = 0..135`). -/
def heightsAt (Hh : Nat → Rat) (R : Nat → Rat) : Nat → Rat :=
  activeBirths.zipIdx.foldl (fun H p => birthStep H p.1 (R p.2)) Hh

/-- The relief vectors of `compile_diagonal_rows`: `0`, `+e_j`, `-e_j`. -/
def reliefZero : Nat → Rat := fun _ => 0
def reliefUnit (j : Nat) (s : Rat) : Nat → Rat := fun i => if i=j then s else 0

/-! ## 2. Nominal values (the `value` binding of X's `x1Of`, heights as a parameter) -/

/-- Python `nominal_values(...)[q][k]` for heights `Hh` (X's `x1Of` body). -/
def nominalValue (P : Nat → Q2) (Hh : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat) (e : List Bool)
    (q k : Nat) : Q2 :=
  let L := layoutOf P N e
  let sel := selectedHinges N e L
  let lp := lP P N L
  let bridges := [0,1,2].map (fun c => (I0 (portIdx c)).1)
  let ph := sourcePhases lp nu (3*nu) (nu*O.1) (nu*O.2) (3*nu*O.1) (3*nu*O.2)
  let comps := [0,1,2].map (fun i => propagate P Hh N L sel (bridges.getD i 0))
  let field := fun (q : Nat) => ([0,1,2].find? (fun i => ((comps.getD i []).getD q none).isSome)).map (fun i =>
    let fl := (((comps.getD i []).getD q none).getD (0,(0,0)))
    let phi := ph.getD i (0,(0,0))
    let root := bridges.getD i 0
    let off := sub2 phi.2 (capS P Hh N L root (lp i))
    (fl.1+phi.1, add2 fl.2 off))
  fieldAt P Hh N L q ((field q).getD (0,(0,0))) (lp ((triList (lface L q)).getD k 0))

/-- Python `ContactRow.evaluate(values)` for the row `(corner_a, corner_b, direction)` of the
pair `(f, g)`: `det(direction, U_g(corner_b) - U_f(corner_a))`. -/
def rowValue (P : Nat → Q2) (Hh : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat) (e : List Bool)
    (f g : Nat) (r : Row) : Rat :=
  det2 r.2.2 (sub2 (nominalValue P Hh nu O N e g r.2.1) (nominalValue P Hh nu O N e f r.1))

/-! ## 3. Contacts and `compile_diagonal_rows` for one state -/

/-- The A/B assembly test of `x1Of`: face `q` lies in the tree of the first port face. -/
def inBOf (N : Nat) (e : List Bool) (q : Nat) : Bool :=
  let parts := (ufTreeParts 1797 allList (selEdges N e allV)).getD []
  let bridges := [0,1,2].map (fun c => (I0 (portIdx c)).1)
  partIdx parts q==partIdx parts (bridges.getD 0 0)

/-- Python `cross_contacts()`: `(f, g, contact)` for A faces `f` (outer) and B faces `g`. -/
def stateContacts (P : Nat → Q2) (N : Nat) (e : List Bool) : List (Nat × Nat × Contact) :=
  let L := layoutOf P N e
  let lp := lP P N L
  let tri := fun q => (triList (lface L q)).map lp
  ((List.range 1797).filter (fun f => !inBOf N e f)).flatMap fun f =>
    ((List.range 1797).filter (fun g => inBOf N e g)).map fun g => (f, g, classifyPair (tri f) (tri g))

def contactRows : Contact → List Row
  | .point rows => rows
  | .edge rows => rows
  | _ => []

def isOverlap : Contact → Bool
  | .overlap => true
  | _ => false

/-- Python `compile_diagonal_rows` for one row `(f, g, r)` of a state, base heights `Hh`. -/
def compileRow (P : Nat → Q2) (Hh : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat) (e : List Bool)
    (f g : Nat) (r : Row) : DiagRow :=
  let val := fun R => rowValue P (heightsAt Hh R) nu O N e f g r
  let c := val reliefZero
  ⟨c, (List.range 136).map fun j => (val (reliefUnit j 1)+val (reliefUnit j (-1)))/2-c⟩

/-- The rows of one decoded state (Python `all_exterior_rows`, inner part). -/
def stateRows (P : Nat → Q2) (Hh : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat) (e : List Bool) :
    List DiagRow :=
  let cs := stateContacts P N e
  if cs.any (fun c => isOverlap c.2.2) then [] else
    cs.flatMap fun c => (contactRows c.2.2).map (compileRow P Hh nu O N e c.1 c.2.1)

/-! ## 4. The stream of the preliminary blueprint -/

/-- All Boolean words of length `n` (a definition; never evaluated for `n = 2697`). -/
def boolWords : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (boolWords n).flatMap fun w => [false::w, true::w]

theorem mem_boolWords : ∀ (n : Nat) (w : List Bool), w.length=n → w∈boolWords n
  | 0, w, h => by simp [boolWords, List.length_eq_zero_iff.mp h]
  | n+1, w, h => by
    cases w with
    | nil => simp at h
    | cons b w =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [boolWords, List.mem_flatMap]
      exact ⟨w, mem_boolWords n w h, by cases b <;> simp⟩

/-- Reference points and heights of a reference output, by vertex label (as X's `x1`). -/
def refP (o : SectionD.BinarySourceAssembly.Output) : Nat → Q2 :=
  fun v => ((Con.refPoint o v).x, (Con.refPoint o v).y)
def refH (o : SectionD.BinarySourceAssembly.Output) : Nat → Rat :=
  fun v => (Con.refPoint o v).z

/-- Python `all_exterior_rows(ExteriorBlueprint(preliminary))`, as a Lean definition. -/
def preliminaryRows (x : W) : List DiagRow :=
  match Con.preliminary x with
  | some o => (boolWords 2697).flatMap fun e =>
      if decode (srcN x) e then stateRows (refP o) (refH o) nuC circumC (srcN x) e else []
  | none => []

/-- **Python's coefficient height `H`** (pass 1 of `reduce_word`), in Lean. -/
def pyH (x : W) : Nat := pyCoeffHeight (preliminaryRows x) (srcN x) (srcT x)

/-! ## 5. Reduction of `RowLibraryBound` to a per-state bound -/

/-- **The per-state row bound** (the remaining obligation): for the preliminary reference `o`
of a valid word, every row of every decoded state has a constant of
`Height (20·bitlen T + 2^17)` and relief coefficients of `Height 2^13`. -/
def StateRowBound (x : W) : Prop :=
  ∀ o, Con.preliminary x=some o → ∀ e : List Bool, e.length=2697 → decode (srcN x) e=true →
    RowLibraryBound (srcT x) (stateRows (refP o) (refH o) nuC circumC (srcN x) e)

theorem rowLibraryBound_preliminary (x : W) (h : StateRowBound x) :
    RowLibraryBound (srcT x) (preliminaryRows x) := by
  intro r hr
  unfold preliminaryRows at hr
  split at hr
  · rename_i o ho
    simp only [List.mem_flatMap] at hr
    obtain ⟨e, he, hr⟩ := hr
    split at hr
    · rename_i hd
      have hlen : e.length=2697 := by
        clear hr hd ho
        suffices ∀ n (w : List Bool), w∈boolWords n → w.length=n from this _ _ he
        intro n
        induction n with
        | zero => intro w hw; simp [boolWords] at hw; simp [hw]
        | succ n ih =>
          intro w hw
          simp only [boolWords, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hw
          obtain ⟨v, hv, rfl | rfl⟩ := hw <;> simp [ih v hv]
      exact h o ho e hlen hd r hr
    · simp at hr
  · simp at hr

/-- **Domination of Python's `H`, modulo the per-state bound.** -/
theorem coeffHeight_dominates_pyH (h : ∀ x src, BinarySource.parse x=some src → StateRowBound x) :
    ∀ x src, BinarySource.parse x=some src → pyH x≤coeffHeight x :=
  coeffHeight_dominates preliminaryRows (fun x src hx => rowLibraryBound_preliminary x (h x src hx))

/-- Every expanded coefficient of every row of the preliminary stream has `Height (coeffHeight x)`,
modulo the per-state bound. -/
theorem preliminary_coefficient_height
    (h : ∀ x src, BinarySource.parse x=some src → StateRowBound x) :
    ∀ x src, BinarySource.parse x=some src → ∀ r, r∈preliminaryRows x →
      ∀ q, q∈expandRow r (baseReliefs (srcN x) (srcT x)) (scale (srcN x) (srcT x)) →
        Height (coeffHeight x) q :=
  expanded_coefficient_height preliminaryRows (fun x src hx => rowLibraryBound_preliminary x (h x src hx))

end ConvexUnfolding.SectionI.Ext
