import NetCompleteness
import TriangleResults

namespace NetSpace
open SingleCut Bridge Complexity ConvexUnfolding
open Bridge.NetReconfiguration (shortest)
set_option maxRecDepth 18000
set_option maxHeartbeats 900000

def System.sameMinimum (s : System) (a b : s.Cuts) (d : Nat) :=
  ∀ r : Rule, ∀ k : Moves, shortest (s.step r k) a b d

def System.missingCommon (s : System) (u : s.Cuts) :=
  ((List.finRange s.edges).filter fun i => s.start i && s.goal i && !u i).length

theorem System.forget (s : System) (r : Rule) (k : Moves) {b c : s.Cuts}
    (h : Reach (s.step r k) b c) : Reach (s.step r .exchange) b c := by
  induction h with
  | refl => exact .refl _
  | step e _ ih => exact .step ⟨e.1,e.2.1,e.2.2.1,trivial⟩ ih

namespace Triangle.Input

def original (x : Input) (r : Rule) : Moves → x.Cut → x.Cut → Prop
  | .exchange => Geometric.Exchange Rat r x.bits
  | .leafPivot => Pivot.PivotStep false r x.bits x.data
  | .leafPivotAtDegreeAtMostFive => Pivot.PivotStep true r x.bits x.data

theorem original_net (x : Input) (r : Rule) (a : x.Cut) :
    x.expand.system.isNet r a ↔ Bridge.Net Rat r x.bits a :=
  ((x.net_equivalence r a).symm.trans (x.net_eq r a).symm).trans (same_nets ℝ r x.bits a)

theorem original_steps (x : Input) (r : Rule) (k : Moves) :
    x.expand.system.step r k = x.original r k := by
  have eq : x.expand.system.step r k = x.step r k.cap := by
    funext a b
    apply propext
    apply (x.transitions r k a b).trans
    change (x.net r a ∧ x.net r b ∧ NetSpace.exchange a b ∧ _) ↔ _
    cases k <;> simp only [Moves.cap,step,exchange,and_true,and_assoc] <;> exact Iff.rfl
  rw [eq]
  cases k with
  | exchange => rw [Moves.cap,step,exchange_eq,original,Geometric.exchange_eq]
  | leafPivot => exact x.step_some r false
  | leafPivotAtDegreeAtMostFive => exact x.step_some r true

theorem paths (x : Input) (r : Rule) (k : Moves) (a b : x.Cut) (d : Nat) :
    Leaf.Path (x.expand.system.step r k) a b d ↔ Leaf.Path (x.original r k) a b d := by
  rw [x.original_steps]
  exact Iff.rfl

theorem distances (x : Input) (a b : x.Cut) (d : Nat) :
    x.expand.system.sameMinimum a b d ↔ NetReconfiguration.sameMinimum x.bits x.data a b d := by
  constructor
  · intro h r
    have eq (k : Moves) := h r k
    simp only [x.original_steps] at eq
    refine ⟨eq .exchange,?_⟩
    intro cap
    cases cap
    · exact eq .leafPivot
    · exact eq .leafPivotAtDegreeAtMostFive
  · intro h r k
    rw [x.original_steps]
    cases k
    · exact (h r).1
    · exact (h r).2 false
    · exact (h r).2 true

theorem count_faces (x : Input) : x.expand.n + 1 = x.data.faces.length :=
  x.face_count.trans (BinaryTarget.meshFromData_bounds _ _ x.good).1

theorem data_of_net {bits : Word} {D : BinaryTarget.Data} {m : Nat} {a : Masks.Mask m}
    (p : BinaryTarget.parse bits = some D) (g : Integral.IntegerMesh bits)
    (u : Bridge.Net Rat .strict bits a) :
    ∃ M, BinaryTarget.meshFromData D = some M ∧ Integral.Lattice D ∧ m = M.edges.length := by
  obtain ⟨E,_,t,_,lat⟩ := g
  have e := Option.some.inj (t.symm.trans p)
  subst E
  obtain ⟨M,h,size,_⟩ := u
  rw [BinaryTarget.parseMesh,p] at h
  exact ⟨M,h,lat,size⟩

theorem pair_of_nets {bits : Word} {D : BinaryTarget.Data} {m : Nat} {a b : Masks.Mask m}
    (p : BinaryTarget.parse bits = some D) (g : Integral.IntegerMesh bits)
    (u : Bridge.Net Rat .strict bits a) (v : Bridge.Net Rat .strict bits b)
    (l : Metric.Adjust.Two a b) (r : Metric.Adjust.Two b a) :
    ∃ y : Instance, y.integerTriangles ∧ y.n+1 = D.faces.length ∧
      y.system.strictEndpoints ∧ y.system.twoDifferences ∧
      ∀ d, NetReconfiguration.sameMinimum bits D a b d ↔
        y.system.sameMinimum y.start y.goal d := by
  obtain ⟨M,h,lat,rfl⟩ := data_of_net p g u
  let x : Input := ⟨bits,D,M,p,h,a,b⟩
  exact ⟨x.expand,x.integral lat,x.count_faces,
    ⟨(x.original_net .strict a).mpr u,(x.original_net .strict b).mpr v⟩,⟨l,r⟩,
    fun d => (x.distances a b d).symm⟩

end Triangle.Input
end NetSpace
