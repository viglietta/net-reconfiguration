import Bridge.LeafLift
import Bridge.Padded

namespace Bridge.Metric.Adjust
open SingleCut SingleCut.Marked SingleCut.Column SingleCut.Column.Seat
open SingleCut.Spokes Plan Padded Leaf
variable {n m : Nat} (I : Instance n)

abbrev Var (n : Nat) := Sum (Fin n) Bool

def assignment (s : Bool) := pack I.start s s

def seats (s : Bool) : Seats (Var n)
  | (.inl i,z) => if I.start i = z then p else q
  | (.inr false,_) => q
  | (.inr true,z) => if s = z then p else vacantQ

noncomputable def mask (t : Labels I.problem m) (s : Bool) :=
  place t.layout (seats I s) (I.problem.switches I.initial)

theorem legal (s : Bool) : models I.problem.cnf (assignment I s) := by
  cases s
  · exact I.legalInitial
  · exact I.legalFinal

theorem same_slots (s : Bool) : I.problem.switches (assignment I s) =
    I.problem.switches I.initial := by
  have same (C : Clause (Fin n)) :
      Digits.count (fun l => assignment I s l.1 = l.2) (C.map oldLiteral) =
      Digits.count (fun l => I.initial l.1 = l.2) (C.map oldLiteral) := by
    unfold Digits.count
    congr 1
    apply List.filter_congr
    intro l h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    rfl
  unfold Problem.switches
  apply congrArg (Slots.prefixBits _)
  unfold Digits.slackFor
  apply List.map_congr_left
  intro C h
  change C ∈ gate (formula I.nodes) (I.marked, !(I.start I.marked)) at h
  simp only [gate,List.mem_cons,List.mem_map] at h
  rcases h with rfl|rfl|⟨D,_,rfl⟩
  · cases s <;> simp [Digits.count, assignment, Instance.initial,pack]
  · cases s <;> simp [Digits.count, assignment, Instance.initial,pack,oldLiteral]
  · rw [same]

theorem bit_loss (s : Bool) (site : Site (Var n) (Slots.Item I.problem.cnf)) (b : Bool) :
    let j := I.problem.switches I.initial
    ((bit (seats I s) j site == b) = true ∧ (bit (seats I (!s)) j site == b) = false) ↔
      (site = .pair (.inr true,s) .P ∧ b = true) ∨
      (site = .pair (.inr true,!s) .P ∧ b = false) := by
  cases site with
  | ordinary j => simp [bit]
  | pair l t =>
    rcases l with ⟨i|z,a⟩
    · simp [bit,seats]
    · cases z <;> cases t <;> cases a <;> cases s <;> cases b <;> simp [bit,seats,setting]

variable (t : Labels I.problem m)

theorem two_cuts (s : Bool) :
    let e := t.edge (.pair (.inr true,s) .P) true
    let f := t.edge (.pair (.inr true,!s) .P) false
    e ≠ f ∧ ∀ k, mask I t s k = true ∧ mask I t (!s) k = false ↔ k = e ∨ k = f := by
  refine ⟨fun h => Bool.noConfusion (t.layout.distinct h).2,?_⟩
  intro k
  constructor
  · intro h
    unfold mask place at h
    cases eq : t.layout.lookup k with
    | none => simp [eq] at h
    | some w =>
      obtain ⟨site,b⟩ := w
      rw [eq] at h
      rcases (bit_loss I s site b).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .inl (t.layout.covers k _ _ eq).symm
      · exact .inr (t.layout.covers k _ _ eq).symm
  · rintro (rfl|rfl)
    all_goals unfold mask; rw [show t.edge = t.layout.edge from rfl,at_edge,at_edge]
    · exact (bit_loss I s _ _).mpr (.inl ⟨rfl,rfl⟩)
    · exact (bit_loss I s _ _).mpr (.inr ⟨rfl,rfl⟩)

end Bridge.Metric.Adjust
