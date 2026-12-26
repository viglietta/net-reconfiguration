import Bridge.WithinAdjacency
import ConvexUnfolding.Nets.Canonical.WGluedClasses
import ConvexUnfolding.Nets.Canonical.WCoreProfile
import ConvexUnfolding.Nets.Canonical.WSelectedGauge

namespace Bridge.Forward.Within
open ConvexUnfolding TriangleSemantics PlaneRigidity MaskAdapter MaskPermutation
open SectionI SectionI.PropW SectionI.PropW.Rows SectionI.PropW.FlatBind
open SectionI.PropW.FlatSep SectionJ.Canonical
open SectionH.CountingExterior.ExteriorMesh

open SectionI.PropW.IdentCore SectionI.Interface
open SingleCut SectionJ.TheoremT.SourcePhase
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

open Chain
open Chain.Cuts hiding Table
open RationalTreeDevelopment SectionI.Fib
variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    {p q H C A k f : Nat} {mask : List Bool}

open ConnectedDevelopment CanonicalTreeUnfolding
open SectionH.CountingExterior.ExteriorDecode

open SectionI.Strong MeshGlue

def occurrence (w : Table) (g k : Nat) : Nat × Nat :=
  (face reg (w.loc g), ((rot reg w g).index (wFiniteCorner k)).val)

variable {reg}

theorem direct {x y : Nat} {a b : Fin 3} (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (adj : Adjacent M mask x y) (eq : GuardOrder.label D x a = GuardOrder.label D y b) :
    MeshIdentified M mask (x,a.val) (y,b.val) := by
  obtain ⟨s,hs,bit,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := adj
  · rcases GuardHinge.endpoint reg.mesh (Fan.valid reg) hs eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .left s hs bit
    · exact .right s hs bit
  · rcases GuardHinge.endpoint reg.mesh (Fan.valid reg) hs eq.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .symm (.left s hs bit)
    · exact .symm (.right s hs bit)

variable (w : Table) (l : Live reg mask) {rep : Nat → Nat → Nat}
    (cert : w.steps.all (wClassStep rep) = true)
    {a b : Nat} (ha : a < w.n) (hb : b < w.n)
    (u : PairClasses.Unglued M mask (face reg (w.loc a)) (face reg (w.loc b)))

def Separate (rep : Nat → Nat → Nat) (a b : Nat) :=
  ∀ i j, i < 3 → j < 3 → rep a i ≠ rep b j

theorem Separate.flip (h : Separate rep a b) : Separate rep b a :=
  fun i j hi hj => (h j i hj hi).symm

include l cert ha hb u in
theorem separate : Separate rep a b := by
  intro i j hi hj eq
  let Q := fun g k => MeshIdentified M mask (occurrence reg w g k)
  have glue : Q a i = Q b j := by
    apply w_classes_glued Q rep w.steps w.ready _ _ _ _ _ (w.covered _ ha) (w.covered _ hb) hi hj eq
    intro s hs
    refine ⟨List.all_eq_true.mp cert _ hs,fun hn => ?_⟩
    have rules := w.hinges s hs
    simp only [wListedHinge,hn,ite_false,decide_eq_true_eq] at rules
    obtain ⟨_,_,h0,h1,_,h2,h3,_⟩ := rules
    have one (x y : Nat) (hx : x < 3) (hy : y < 3)
        (key : (x = sKa s ∧ y = sFa s) ∨ (x = sKb s ∧ y = sFb s)) :
        Q (sG s) x = Q (sF s) y := by
      have xeq : wFiniteCorner x = ⟨x,hx⟩ := w_finite_corner ⟨x,hx⟩
      have yeq : wFiniteCorner y = ⟨y,hy⟩ := w_finite_corner ⟨y,hy⟩
      have ge := direct reg (join w l hs hn)
        (step_read w reg hs hn (a:=⟨x,hx⟩) (b:=⟨y,hy⟩) key)
      unfold Q occurrence
      rw [xeq,yeq]
      exact funext fun _ => propext ⟨fun t => .trans (.symm ge) t, fun t => .trans ge t⟩
    exact ⟨one _ _ h0 h2 (.inl ⟨rfl,rfl⟩),one _ _ h1 h3 (.inr ⟨rfl,rfl⟩)⟩
  have joined : MeshIdentified M mask (occurrence reg w a i) (occurrence reg w b j) := by
    change Q a i _
    rw [glue]
    exact .refl _
  have yes := (GluedPart.meshGlueB_iff M mask (Fan.valid reg) _ _ _
    (limit reg w ha) (limit reg w hb) ((rot reg w a).index (wFiniteCorner i)).isLt).mpr
    ⟨_,((rot reg w b).index (wFiniteCorner j)).isLt,joined⟩
  exact Bool.noConfusion (yes.symm.trans (u.2 _))

theorem Separate.no_mate (h : Separate rep a b) (i : Nat) (hi : i < 3) :
    wMate rep a i b ≠ true := by
  intro e
  obtain ⟨j,hj,eq⟩ := List.any_eq_true.mp e
  exact h _ _ hi (List.mem_range.mp hj) (beq_iff_eq.mp eq)

end
end Bridge.Forward.Within
