import Bridge.GuardReady
import ConvexUnfolding.Polyhedron.Generator.ReferenceEmission

namespace Bridge.FixedPhysical
open ConvexUnfolding RationalArea SectionC SectionI
open CircuitProgram LiteralStellarBirth LiteralBodyCertificate HistoryPlan
open FixedGuardData FixedGuardConstruction ReferenceOrderChecks
open ExprSafety PointwiseEvaluation PointwiseSpatialArea AnalyticCircuit
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 700000

def env := (run [] MacroCircuitData.program).getD []

variable (N J T H : Nat)

def facets : List EFacet :=
  (CyclicHistory.history (MacroCircuitLift.facets env)
    (fixedActions (Baseline.relief N J T H))).getD []

def cert : Certificate := (checkBody (facets N J T H)).getD ⟨0,0⟩

def vertex (v : Nat) : E3 :=
  let i := FixedReference.pick v
  let expr := do
    let q ← labels14[i]?
    let f ← (facets N J T H)[i]?
    Con.cornerOf v q f
  expr.getD ⟨0,0,0⟩

def point (k v : Nat) : Q3 :=
  (vertex N J T H v).value (GuardErrors.t k)

def index (i : Nat) : Nat := (rowAt (i+1)).1

def areaAt (fs : List EFacet) (k i : Nat) : Rat :=
  match fs[index i]? with
  | none => 0
  | some f => 2 * value (GuardErrors.t k) (physicalArea f)

def area (k i : Nat) : Rat := areaAt (facets N J T H) k i

theorem specification :
    run [] MacroCircuitData.program = some env ∧
    CyclicHistory.history (MacroCircuitLift.facets env) (fixedActions (Baseline.relief N J T H))
        = some (facets N J T H) ∧
    (facets N J T H).length = 1798 ∧
    checkBody (facets N J T H) = some (cert N J T H) ∧
    SemanticBounds (facets N J T H) (cert N J T H) ∧
    ∀ s, InDomain (cert N J T H).domain (s*s) → ∀ f ∈ facets N J T H,
      0 < value (s*s) (physicalArea f) ∧ IsSpatialArea s f (value (s*s) (physicalArea f)) := by
  obtain ⟨e,fs,c,exec,hist,len,checked,bounds,areas⟩ :=
    fixed_guard_baseline_spatial_body (Baseline.relief N J T H)
  have first : env = e := by rw [env,exec]; rfl
  have second : facets N J T H = fs := by rw [facets,first,hist]; rfl
  have third : cert N J T H = c := by rw [cert,second,checked]; rfl
  rw [first,second,third]
  refine ⟨exec,hist,len,checked,bounds,?_⟩
  intro s domain f hf
  obtain ⟨_,_,pos,sq,_⟩ := areas s domain f hf
  exact ⟨pos,sq⟩

theorem history :
    ∃ st : KeyedInterpreter.State, KeyedInterpreter.readFaces st labels14 = some (facets N J T H) := by
  obtain ⟨_,hist,_⟩ := specification N J T H
  obtain ⟨cs,st,_,_,labels,cyclic,read,_⟩ :=
    FixedAssociation.fixed_keyed_association env 0 (Baseline.relief N J T H)
  have eq := Option.some.inj (cyclic.symm.trans hist)
  have id0 : mapLabels (sourceShift 0) = id := by
    funext t; simp [mapLabels,sourceShift]
  rw [labels,id0,List.map_id,eq] at read
  exact ⟨st,read⟩

private theorem pair {α β : Type} {a : α} {b : β} {xs : List α} {ys : List β} {i : Nat}
    (h : xs[i]? = some a) (g : ys[i]? = some b) : (a,b) ∈ xs.zip ys := by
  obtain ⟨u,rfl⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨v,rfl⟩ := List.getElem?_eq_some_iff.mp g
  have len : i < (xs.zip ys).length := by rw [List.length_zip]; omega
  have mem := List.getElem_mem len
  rw [List.getElem_zip] at mem
  exact mem

theorem read {st : KeyedInterpreter.State}
    (labels : KeyedInterpreter.readFaces st labels14 = some (facets N J T H))
    {i : Nat} {f : EFacet} {q : Labels}
    (hf : (facets N J T H)[i]? = some f) (hq : labels14[i]? = some q) :
    KeyedInterpreter.readFacet st q = some f := by
  apply (Con.readFaces_zip _ _ _ labels).2 (q,f)
  exact pair hq hf

theorem selected (v : Nat) (hv : v < 901) :
    ∃ f, (facets N J T H)[FixedReference.pick v]? = some f ∧
      ∃ q, labels14[FixedReference.pick v]? = some q ∧
        Con.cornerOf v q f = some (vertex N J T H v) := by
  obtain ⟨q,hq,mem⟩ := FixedReference.picked v hv
  obtain ⟨st,ls⟩ := history N J T H
  have bound := List.getElem?_eq_some_iff.mp hq
  have len := (Con.readFaces_zip _ _ _ ls).1
  have hi : FixedReference.pick v < (facets N J T H).length := by rw [←len]; exact bound.choose
  have hf := List.getElem?_eq_getElem hi
  refine ⟨_,hf,q,hq,?_⟩
  obtain ⟨e,he⟩ := Con.cornerOf_isSome q (facets N J T H)[FixedReference.pick v] v mem
  rw [he]
  simp only [vertex,hq,hf]
  change some e = some ((Con.cornerOf v q (facets N J T H)[FixedReference.pick v]).getD _)
  rw [he]
  rfl

theorem stored {st : KeyedInterpreter.State}
    (labels : KeyedInterpreter.readFaces st labels14 = some (facets N J T H))
    (v : Nat) (hv : v < 901) : st.points v = some (vertex N J T H v) := by
  obtain ⟨f,hf,q,hq,key⟩ := selected N J T H v hv
  exact Con.cornerOf_store _ _ _ _ _ (read N J T H labels hf hq) key

end
end Bridge.FixedPhysical
