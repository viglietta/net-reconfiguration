import Bridge.PivotBinary
import Bridge.LeafGraphDistance

namespace Bridge.Refinements
open SingleCut Complexity ConvexUnfolding
open Leaf Metric.Adjust
open Emit.Fixed (word)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

variable {m : Nat} {a b : Masks.Mask m} {bits : Word} {D : BinaryTarget.Data}
  {budget : Nat → Prop}

private theorem strict_to_rule (r : Rule) (h : Net Rat .strict bits a) : Net Rat r bits a :=
  (net_iff Rat r _ _).mp ((conditions Rat r).2 h)

theorem allow (cap : Bool) (r : Rule) (h : StrictLeaf bits D a b) :
    Pivot.PivotStep cap r bits D a b := by
  obtain ⟨v,i,j,ne,left,right⟩ := h.2
  have small := ((left i).mpr rfl).1.1
  have eq (e : Fin m) : Pivot.Scan.eligible cap D v e ↔ Pivot.allowed D v e :=
    ⟨fun p => ⟨small,p.2⟩,fun p => ⟨fun _ => small,p.2⟩⟩
  refine ⟨forget h,v,i,j,ne,?_,?_⟩
  · intro e
    rw [eq,left]
  · intro e
    rw [eq,right]

theorem require (r : Rule) (h : Masks.Step (valid r bits) a b) : Weak bits a b :=
  ⟨(net_iff Rat .weak _ _).mpr ((conditions Rat r).1 h.1),
   (net_iff Rat .weak _ _).mpr ((conditions Rat r).1 h.2.1),h.2.2⟩

theorem pivot_distance (h : Exact bits D a b budget) (cap : Bool) (r : Rule) (B : Nat) :
    Within (Pivot.PivotStep cap r bits D) a b B ↔ budget B :=
  h.between (allow cap r) (fun e => require r e.1) B

private theorem connected_iff {R : Masks.Mask m → Masks.Mask m → Prop}
    (eq : ∀ B, Within R a b B ↔ budget B) : Reach R a b ↔ ∃ B, budget B := by
  constructor
  · intro h
    obtain ⟨k,p⟩ := Reach_to_walk h unitCost
    exact ⟨k,(eq k).mp ⟨k,p,Nat.le_refl _⟩⟩
  · rintro ⟨k,p⟩
    obtain ⟨_,q,_⟩ := (eq k).mpr p
    exact q.reach

theorem both (h : Exact bits D a b budget) (r : Rule) :
    (Binary.language r (Binary.instanceWord bits a b) ↔ ∃ B, budget B) ∧
    ∀ cap, Pivot.language cap r (Binary.instanceWord bits a b) ↔ ∃ B, budget B := by
  obtain ⟨M,parsed,sz,_⟩ := h.start
  have mesh : BinaryTarget.meshFromData D = some M := by
    rw [BinaryTarget.parseMesh,h.parsed] at parsed
    exact parsed
  have x := strict_to_rule r h.start
  have y := strict_to_rule r h.finish
  constructor
  · rw [Binary.on_mesh r parsed sz,correct Rat,and_iff_right x,and_iff_right y]
    exact connected_iff (h.between forget (require r))
  · intro cap
    rw [Pivot.on_mesh cap r h.parsed mesh sz,and_iff_right x,and_iff_right y]
    exact connected_iff (pivot_distance h cap r)

theorem marked {n : Nat} (I : Instance n) :
    (∃ B, Metric.Adjust.MarkedBudget I B) ↔ I.canReverse := by
  constructor
  · rintro ⟨_,y,_,p,ok,_⟩
    exact ⟨y,p.reach,ok⟩
  · rintro ⟨y,p,ok⟩
    obtain ⟨k,q⟩ := Reach_to_walk p (price (Marked.formula I.nodes))
    exact ⟨2*k+28,y,k,q,ok,Nat.le_refl _⟩

def Close (w : Word) : Prop :=
  ∃ (m : Nat) (mesh : Word) (a b : Masks.Mask m),
    w = Binary.instanceWord mesh a b ∧ Integral.IntegerMesh mesh ∧
    Two a b ∧ Two b a ∧ Net Rat .strict mesh a ∧ Net Rat .strict mesh b

theorem output (i : NCLWord.Input) :
    let w := Integral.Adjust.compile (word i)
    Close w ∧ ∀ r, (i.2.canReverse ↔ Binary.language r w) ∧
      ∀ cap, i.2.canReverse ↔ Pivot.language cap r w := by
  obtain ⟨m,mesh,d,x,y,eq,lattice,xy,yx,h⟩ := Metric.Adjust.printed_distance i
  dsimp only
  rw [eq]
  refine ⟨⟨m,mesh,x,y,rfl,lattice,xy,yx,h.start,h.finish⟩,?_⟩
  intro r
  have q := both h r
  exact ⟨(marked i.2).symm.trans q.1.symm,
    fun cap => (marked i.2).symm.trans (q.2 cap).symm⟩

theorem reduction (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ w, Close (f w) ∧
      ∀ r : Rule, (A w ↔ Binary.language r (f w)) ∧
        ∀ cap : Bool, A w ↔ Pivot.language cap r (f w) := by
  obtain ⟨i,fast,ok⟩ := TwoRows.signed_hard A h
  refine ⟨_,Integral.Adjust.compile_poly.comp fast,?_⟩
  intro w
  obtain ⟨pair,result⟩ := output (i w)
  exact ⟨pair,fun r => ⟨(ok w).trans (result r).1,fun cap =>
    (ok w).trans ((result r).2 cap)⟩⟩

theorem complete (cap : Bool) (r : Rule) : Complete (Pivot.language cap r) := by
  refine ⟨Pivot.membership cap r,?_⟩
  intro A h
  obtain ⟨f,time,ok⟩ := reduction A h
  exact ⟨f,time,fun w => ((ok w).2 r).2 cap⟩

end
end Bridge.Refinements
