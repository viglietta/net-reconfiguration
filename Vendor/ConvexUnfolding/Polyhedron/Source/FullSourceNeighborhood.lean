module

public import ConvexUnfolding.Polyhedron.Source.UniqueDirectedNeighbors
public import ConvexUnfolding.Polyhedron.Source.SourceReferenceSplice

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Complete source neighborhoods in the actual upper/source/lower face emission.
No fixed face can contain a reserved source label. -/

@[expose] public section
namespace ConvexUnfolding.SectionD.FullSourceNeighborhood
open ConvexUnfolding.SectionC
open HistoryPlan KeyedInterpreter FixedGuardConstruction FaceRenaming
  SourceRows SourceReferenceSplice SourceIncidence DirectedSourceCorners UniqueDirectedNeighbors

theorem shifted_label_avoids (n i v : Nat) (hi : i<n) : sourceShift n v≠285+i := by
  unfold sourceShift
  split <;> omega

theorem fixed_face_avoids_source (n i : Nat) (hi : i<n) (f : Labels)
    (hf : f∈fixedLabels n) : 285+i∉corners f := by
  obtain ⟨t,ht,he⟩ := List.mem_map.mp hf
  subst f
  rw [corners_map]
  intro hm
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hm
  exact shifted_label_avoids n i v hi he

theorem fixed_incident_empty (n i : Nat) (hi : i<n) : incident (fixedLabels n) (285+i)=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro f hf he
  exact fixed_face_avoids_source n i hi f hf (of_decide_eq_true he)

theorem incident_empty_of_subset (fs gs : List Labels) (v : Nat)
    (he : incident fs v=[]) (hm : ∀ f, f∈gs → f∈fs) : incident gs v=[] := by
  have hf := List.filter_eq_nil_iff.mp he
  exact List.filter_eq_nil_iff.mpr (fun f hfg => hf f (hm f hfg))

/-- Retained fixed faces do not alter even the list order of incident
source faces under the exact first-child/upper-tail/children/lower splice. -/
theorem incident_splice (fixed source : List Labels) (v : Nat)
    (hf : incident fixed v=[]) : incident (splice fixed source) v=incident source v := by
  have hu : incident ((fixed.drop 1).take 561) v=[] :=
    incident_empty_of_subset fixed _ v hf
      (fun f hm => List.mem_of_mem_drop (List.mem_of_mem_take hm))
  have hl : incident (fixed.drop 562) v=[] :=
    incident_empty_of_subset fixed _ v hf (fun f hm => List.mem_of_mem_drop hm)
  simp only [splice,incident_append,hu,hl,List.append_nil,List.nil_append]
  rw [←incident_append,List.take_append_drop]

theorem full_incident_source (n i : Nat) (hi : i<n) :
    incident (fullLabels n) (285+i)=incident (labels 2 285 n) (285+i) :=
  incident_splice _ _ _ (fixed_incident_empty n i hi)

/-- Every recorded source star is the complete incident-face scan of the
full actual output, with no additional fixed/guard/baseline faces. -/
theorem full_stars_incident (n : Nat) :
    ∀ s, s∈stars 2 285 n → incident (fullLabels n) s.1=s.2 := by
  intro s hs
  have hb := stars_bounds 2 285 n s hs
  have hi : s.1-285<n := by omega
  have he : 285+(s.1-285)=s.1 := by omega
  have hfull := full_incident_source n (s.1-285) hi
  rw [he] at hfull
  rw [hfull]
  exact stars_incident 2 285 n (by decide) (by decide) s hs

/-- The star stream includes each and only each of the N reserved source
labels, in their original allocation order. -/
theorem full_source_labels (n : Nat) :
    (stars 2 285 n).map Prod.fst=(List.range n).map (fun i => 285+i) :=
  stars_labels 2 285 n

theorem full_source_coverage (n v : Nat) :
    (∃ s, s∈stars 2 285 n ∧ s.1=v) ↔ 285≤v ∧ v<285+n :=
  stars_coverage 2 285 n v

theorem full_source_unique (n i : Nat) (hi : i<n) : UniqueDirected (fullLabels n) (285+i) := by
  obtain ⟨s,hs,he⟩ := (full_source_coverage n (285+i)).mpr (by omega)
  have h := stars_unique (fullLabels n) 2 285 n (by decide) (by decide)
    (full_stars_incident n) s hs
  simpa only [he] using h

theorem full_source_lastWrite (n i : Nat) (hi : i<n) (gradient : Labels→SourceFanGeometry.Gradient) :
    lastWriteCurvature (fullLabels n) (285+i) gradient=
      curvature (fullLabels n) (285+i) gradient :=
  lastWriteCurvature_eq _ _ (full_source_unique n i hi) gradient

end ConvexUnfolding.SectionD.FullSourceNeighborhood
