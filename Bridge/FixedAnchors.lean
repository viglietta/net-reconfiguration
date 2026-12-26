import Bridge.FixedAccuracy
import ConvexUnfolding.Polyhedron.Source.FixedSourceBoundary

namespace Bridge.FixedPhysical
open ConvexUnfolding RationalArea SectionC SectionI SectionH.FixedSupport
open LiteralStellarBirth FixedGuardData FixedGuardConstruction HistoryPlan
open ExprSafety PointwiseEvaluation Con.RefSem SourceRootAdapter
open CircuitProgram SourceFanGeometry SourcePlacement
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 180000

private theorem jet_eq {a b : E3} (h : a.jet = b.jet) :
    toQ3 (refPt a) = toQ3 (refPt b) :=
  congrArg (fun j : SectionB.StellarBirthJet.J3 => (⟨j.x.value,j.y.value,j.z.value⟩ : Q3)) h

private theorem roots {d : List Node} (exec : run [] MacroCircuitData.program = some d) (u : Rat) :
    (macroRoot0 d).value u = toQ3 (refPt (macroRoot0 d)) ∧
    (macroRoot1 d).value u = toQ3 (refPt (macroRoot1 d)) ∧
    (macroRoot2 d).value u = toQ3 (refPt (macroRoot2 d)) := by
  obtain ⟨x,y,z,_⟩ := macro_roots_value d exec u
  obtain ⟨a,b,c,_⟩ := macro_roots_jet d exec
  rw [x,y,z,jet_eq a,jet_eq b,jet_eq c]
  exact ⟨rfl,rfl,rfl⟩

private theorem root_store (d : List Node) (r : Nat → Rat) (fs : List EFacet)
    (hist : CyclicHistory.history (MacroCircuitLift.facets d) (fixedActions r) = some fs) :
    ∃ st : KeyedInterpreter.State, KeyedInterpreter.readFaces st labels14 = some fs ∧
      st.points 0 = some (macroRoot0 d) ∧ st.points 1 = some (macroRoot1 d) ∧
      st.points 2 = some (macroRoot2 d) := by
  obtain ⟨out,st,_,key,labels,cyclic,read,_⟩ :=
    FixedAssociation.fixed_keyed_association d 0 r
  have eq := Option.some.inj (cyclic.symm.trans hist)
  have id0 : mapLabels (sourceShift 0) = id := by
    funext t; simp [mapLabels,sourceShift]
  rw [labels,id0,List.map_id,eq] at read
  obtain ⟨a,b,c,_⟩ := FixedSourceBoundary.fixed_source_lookups d 0 r st key
  exact ⟨st,read,a,b,c⟩

variable (N J T H : Nat)

theorem anchor (k v : Nat) (hv : v < 3) :
    point N J T H k v = toQ3 (FixedReference.shape N J T H v) := by
  obtain ⟨exec,hist,_⟩ := specification N J T H
  obtain ⟨x,y,z⟩ := roots exec (GuardErrors.t k)
  obtain ⟨st,labels,a,b,c⟩ := root_store env (Baseline.relief N J T H) (facets N J T H) hist
  have hv' : v < 901 := by omega
  rw [point,←jet N J T H v hv']
  have s := (stored N J T H labels v hv').symm
  have num : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases num with rfl|rfl|rfl
  · rw [Option.some.inj (s.trans a)]; exact x
  · rw [Option.some.inj (s.trans b)]; exact y
  · rw [Option.some.inj (s.trans c)]; exact z

end
end Bridge.FixedPhysical
