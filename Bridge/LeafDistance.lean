import Bridge
import Bridge.PivotPhysical
import Bridge.Metric
import Bridge.LeafLift
import Bridge.LeafMarked

namespace Bridge.Leaf
open SingleCut Complexity ConvexUnfolding
noncomputable section

def Within {α : Type} (R : α → α → Prop) (a z : α) (bound : Nat) : Prop :=
  ∃ k, Path R a z k ∧ k ≤ bound

theorem Within.mono {α : Type} {R S : α → α → Prop} {a z : α} {bound : Nat}
    (sub : ∀ {x y}, R x y → S x y) (ok : Within R a z bound) : Within S a z bound := by
  obtain ⟨k,p,le⟩ := ok
  refine ⟨k,?_,le⟩
  clear le
  induction p with
  | refl => exact .refl _
  | step e _ ih => exact .step (sub e) ih

variable {m : Nat} {bits : Word} {raw : BinaryTarget.Data} {a z : Masks.Mask m}

abbrev StrictLeaf (bits : Word) (raw : BinaryTarget.Data) :=
  @Step m (valid .strict bits) (Pivot.allowed raw)

abbrev Weak (bits : Word) := @Masks.Step m (valid .weak bits)

theorem forget {r : Rule} (step : StrictLeaf bits raw a z) : Masks.Step (valid r bits) a z := by
  obtain ⟨ha,hz,diff⟩ := step.1
  exact ⟨(conditions Rat r).2 ((net_iff Rat _ _ _).mp ha),
    (conditions Rat r).2 ((net_iff Rat _ _ _).mp hz),diff⟩

structure Exact (bits : Word) (raw : BinaryTarget.Data) (a z : Masks.Mask m)
    (budget : Nat → Prop) : Prop where
  parsed : BinaryTarget.parse bits = some raw
  start : Net Rat .strict bits a
  finish : Net Rat .strict bits z
  weak : ∀ b, Within (Weak bits) a z b ↔ budget b
  leaf : ∀ b, Within (StrictLeaf bits raw) a z b ↔ budget b

variable {budget : Nat → Prop}

theorem Exact.between (exactness : Exact bits raw a z budget)
    {R : Masks.Mask m → Masks.Mask m → Prop}
    (allows : ∀ {x y}, StrictLeaf bits raw x y → R x y)
    (requires : ∀ {x y}, R x y → Weak bits x y)
    (b : Nat) : Within R a z b ↔ budget b :=
  ⟨fun h => (exactness.weak b).mp (h.mono requires),
   fun h => ((exactness.leaf b).mpr h).mono allows⟩

theorem Exact.reprice (exactness : Exact bits raw a z budget) {other : Nat → Prop}
    (eq : ∀ k, budget k ↔ other k) : Exact bits raw a z other :=
  ⟨exactness.parsed,exactness.start,exactness.finish,
    fun b => (exactness.weak b).trans (eq b), fun b => (exactness.leaf b).trans (eq b)⟩

set_option maxRecDepth 18000
set_option maxHeartbeats 1300000

theorem realized_inverse {n : Nat} {I : Instance n} {V : Type} {b : Body I.problem V m}
    (g : Realization I b bits) :
    ({ b with valid := valid .weak bits } : Body I.problem V m).G1 := by
  have mesh := BinaryTarget.parseMesh_valid _ _ g.parsed
  have sum := g.account.trans (LoadScale.ends _ _ _).2.2
  have cap : b.cap = LoadScale.T g.P (b.scale * I.problem.U - g.h) g.h + g.h := by
    rw [Body.cap,g.offset]
    exact LoadScale.offset _ _ _ _ g.range
  exact Inverse.discharge .weak (inverse_of_obstructions g.numbers g.parsed
    (Disk.table_rejection g.disks) (RootBudget.tests mesh (RootSources.bind g.roots))
    sum cap g.width)

variable {n : Nat} (I : Instance n) (data : Assembled.Data I bits)

abbrev model := Installed.model I bits (Assembled.rows I bits data)

abbrev endpoint := (model I data).endpoint

theorem upper (r : Rule) (a j) (fit : SingleCut.Column.Fits I.problem.hardware a j) :
    valid r bits (Spokes.place (model I data).layout a j) = true := by
  let g := Installed.realize I bits _ (Assembled.install I bits data)
  exact (conditions Rat r).2 (Opening.strict g.parsed (g.layouts a j fit))

theorem lower : (model I data).G1 :=
  realized_inverse (Installed.realize I bits _ (Assembled.install I bits data))

def Budget {ι : Type} (d : Problem ι) (x y : ι → Bool) (b : Nat) : Prop :=
  ∃ k, Flips d x y k ∧ k ≤ b

theorem canonical {x y : Sum (Fin n) Bool → Bool} (hx : Marked.models I.problem.cnf x)
    (hy : Marked.models I.problem.cnf y) :
    Exact bits data.raw (endpoint I data x) (endpoint I data y) (Budget I.problem x y) := by
  have lo (b : Nat) (p : Within (Weak bits) (endpoint I data x) (endpoint I data y) b) :
      Budget I.problem x y b := by
    obtain ⟨k,h,le⟩ := p
    obtain ⟨l,walk,lim⟩ := Metric.lower (d := I.problem) (test := valid .weak bits)
      (t := Pivot.tbl I data.body) (Pivot.official I data.body)
      (lower I data) (upper I data .weak) hx hy h
    exact ⟨l,walk,Nat.le_trans lim le⟩
  have hi (b : Nat) (p : Budget I.problem x y b) :
      Within (StrictLeaf bits data.raw) (endpoint I data x) (endpoint I data y) b := by
    obtain ⟨k,h,le⟩ := p
    exact ⟨k,lift I.problem (Pivot.numbered I data.body) (upper I data .strict) h,le⟩
  exact ⟨data.read,
    (net_iff Rat .strict _ _).mp (upper I data .strict _ _ (I.problem.fits hx)),
    (net_iff Rat .strict _ _).mp (upper I data .strict _ _ (I.problem.fits hy)),
    fun b => ⟨lo b,fun p => (hi b p).mono forget⟩,
    fun b => ⟨fun p => lo b (p.mono forget), hi b⟩⟩

def MarkedBudget (b : Nat) : Prop :=
  ∃ y k, Reversals I I.start y k ∧ y I.marked ≠ I.start I.marked ∧ 2*k + 18 ≤ b

theorem designated :
    Exact bits data.raw (endpoint I data I.initial) (endpoint I data I.final) (MarkedBudget I) :=
  (canonical I data I.legalInitial I.legalFinal).reprice (instance_budget I)

end
end Bridge.Leaf
