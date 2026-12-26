module

public import ConvexUnfolding.Nets.TheoremT.ContactGeometry

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Quantitative source error on the actual emitted exterior rows

The fixed roots, layout boxes, genuine common-corner indices, and signed edge
directions are discharged from the literal classifier. The only source-data
premises are the mass and centered-moment estimates proved separately for the
scanned source constructor. Binding the aggregate model to the actual whole
tree field is still the distinct port-holonomy theorem.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
  ConvexUnfolding.SectionC.CircuitBounds ConvexUnfolding.SectionI.Interface
  ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SectionC.SourceMassBounds

theorem phase_difference_bound8 (P : Nat → Q2) (s0 s nu E : Rat) (m0 m O p : Q2)
    (hE : 0≤E) (hs0 : Bounded (s0-nu) E) (hs : Bounded (s-3*nu) E)
    (hm0 : Box (sub2 m0 (scale2 s0 O)) (E/4)) (hm : Box (sub2 m (scale2 s O)) (E/4))
    (hr : RootBounds P O) (hp : Box p 8) (i : Nat) (hi : i<3) :
    Box (sub2 (phaseAt ((sourcePhases P s0 s m0.1 m0.2 m.1 m.2).getD i (0,(0,0))) p)
      (phaseAt ((sourcePhases P nu (3*nu) (nu*O.1) (nu*O.2) (3*nu*O.1) (3*nu*O.2)).getD i (0,(0,0))) p)) (31*E) := by
  have hell : ∀ j, j=0 ∨ j=2 → Bounded (ell P s m j-3*nu*tri3 (bary P O) j) (2*E) := by
    intro j hj
    have h := ell_difference_bound P s (3*nu) E (E/4) m O j
      (hr.2.2.2 j hj).1 (hr.2.2.2 j hj).2.1 (hr.2.2.2 j hj).2.2 hs hm
    have he : E+4*(E/4)=2*E := by grind
    rw [he] at h
    exact h
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · rw [phase_zero_difference]
    have ha := box_scale _ _ _ _ hs0 (box_sub p O 8 2 hp hr.1)
    have hb := box_scale _ _ _ _ (hell 0 (Or.inl rfl)) (box_sub p (P 0) 8 2 hp hr.2.1)
    have hc := box_J _ _ (box_sub _ _ _ _ (box_sub _ _ _ _ ha hm0) hb)
    exact box_mono _ _ _ hc (by grind)
  · rw [phase_one_difference]
    have h := box_scale _ _ _ _ (hell 2 (Or.inr rfl)) (box_J _ _ (box_sub p (P 2) 8 2 hp hr.2.2.1))
    exact box_mono _ _ _ h (by grind)
  · rw [phase_two,phase_two P nu (3*nu) (nu*O.1,nu*O.2) (3*nu*O.1,3*nu*O.2) p]
    simp only [sub2,Rat.sub_self]
    exact box_zero _ (by grind)

theorem sourceValue_error8 (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : W)
    (hP : FootprintAt P N) (s0 s nu E : Rat) (m0 m : Q2) (q k : Nat)
    (hE : 0≤E) (hs0 : Bounded (s0-nu) E) (hs : Bounded (s-3*nu) E)
    (hm0 : Box (sub2 m0 (scale2 s0 circumC)) (E/4))
    (hm : Box (sub2 m (scale2 s circumC)) (E/4)) (hq : q<1797) (hk : k<3) :
    Box (sub2 (sourceValue P H N e s0 s m0 m q k) (nominalValue P H nu circumC N e q k)) (31*E) := by
  rw [nominalValue_eq]
  unfold sourceValue
  dsimp only
  apply nvWith_phase_bound
  · grind
  · intro i hi
    exact phase_difference_bound8 _ s0 s nu E m0 m circumC _ hE hs0 hs hm0 hm
      (root_bounds P N e hP) (layout_getD_box P N e hP q hq k hk) i hi

theorem layoutTri_box (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (q : Nat) (hq : q<1797) (p : Q2) (hp : p∈layoutTri P N e q) : Box p 8 := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
  simp only [triList,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with h0|h1|h2
  · rw [h0]
    exact layout_getD_box P N e hP q hq 0 (by decide)
  · rw [h1]
    exact layout_getD_box P N e hP q hq 1 (by decide)
  · rw [h2]
    exact layout_getD_box P N e hP q hq 2 (by decide)

theorem isRow_classifier (P : Nat → Q2) (N : Nat) (e : W) (f g : Nat) (r : Row)
    (hr : IsRow P N e f g r) :
    f<1797 ∧ g<1797 ∧ r∈contactRows (classifyPair (layoutTri P N e f) (layoutTri P N e g)) := by
  obtain ⟨c,hc,hf,hg,hr⟩ := hr
  unfold stateContacts at hc
  dsimp only at hc
  obtain ⟨f',hf',hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨g',hg',he⟩ := List.mem_map.mp hm
  cases he
  dsimp only at hf hg hr
  subst f'
  subst g'
  exact ⟨List.mem_range.mp (List.mem_filter.mp hf').1,List.mem_range.mp (List.mem_filter.mp hg').1,hr⟩

/-- All geometry premises for quantitative transport are derived from the
literal `IsRow` predicate and fixed footprint. -/
theorem isRow_geometry (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (f g : Nat) (r : Row) (hr : IsRow P N e f g r) :
    f<1797 ∧ g<1797 ∧ r.1<3 ∧ r.2.1<3 ∧
      (layoutTri P N e f).getD r.1 (0,0)=(layoutTri P N e g).getD r.2.1 (0,0) ∧ Box r.2.2 16 := by
  obtain ⟨hf,hg,hc⟩ := isRow_classifier P N e f g r hr
  obtain ⟨h1,h2,h3,h4⟩ := classify_row_bounds (layoutTri P N e f) (layoutTri P N e g) 8
    (by decide) (layoutTri_box P N e hP f hf) (layoutTri_box P N e hP g hg) r hc
  have hlf : (layoutTri P N e f).length=3 := by simp [layoutTri,triList]
  have hlg : (layoutTri P N e g).length=3 := by simp [layoutTri,triList]
  rw [hlf] at h1
  rw [hlg] at h2
  rw [show (2:Rat)*8=16 by grind] at h4
  exact ⟨hf,hg,h1,h2,h3,h4⟩

/-- Every emitted exterior row changes by at most `1984E` at actual aggregates. -/
theorem emitted_sourceRow_error (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : W)
    (hP : FootprintAt P N) (s0 s nu E : Rat) (m0 m : Q2)
    (hE : 0≤E) (hs0 : Bounded (s0-nu) E) (hs : Bounded (s-3*nu) E)
    (hm0 : Box (sub2 m0 (scale2 s0 circumC)) (E/4))
    (hm : Box (sub2 m (scale2 s circumC)) (E/4))
    (f g : Nat) (r : Row) (hr : IsRow P N e f g r) :
    Bounded (sourceRow P H N e s0 s m0 m f g r-rowValue P H nu circumC N e f g r) (1984*E) := by
  obtain ⟨hf,hg,h1,h2,_,hd⟩ := isRow_geometry P N e hP f g r hr
  have hleft := sourceValue_error8 P H N e hP s0 s nu E m0 m f r.1 hE hs0 hs hm0 hm hf h1
  have hright := sourceValue_error8 P H N e hP s0 s nu E m0 m g r.2.1 hE hs0 hs hm0 hm hg h2
  unfold sourceRow rowValue
  rw [row_difference]
  have h := det_box _ _ _ _ hd (box_sub _ _ _ _ hright hleft)
  have he : (2:Rat)*16*(31*E+31*E)=1984*E := by grind
  rw [he] at h
  exact h

theorem actual_sourceRow_error (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (ho : Con.reference coeffHeight x=some o)
    (e : W) (s0 s : Rat) (m0 m : Q2)
    (hs0 : Bounded (s0-nuC) (massBudget (srcT x) (compressionBits (coeffHeight x))))
    (hs : Bounded (s-3*nuC) (massBudget (srcT x) (compressionBits (coeffHeight x))))
    (hm0 : Box (sub2 m0 (scale2 s0 circumC)) (massBudget (srcT x) (compressionBits (coeffHeight x))/4))
    (hm : Box (sub2 m (scale2 s circumC)) (massBudget (srcT x) (compressionBits (coeffHeight x))/4))
    (f g : Nat) (r : Row) (hr : IsRow (refP o) (srcN x) e f g r) :
    Bounded (sourceRow (refP o) (refH o) (srcN x) e s0 s m0 m f g r-
      rowValue (refP o) (refH o) nuC circumC (srcN x) e f g r)
      (1984*massBudget (srcT x) (compressionBits (coeffHeight x))) := by
  have ht : 0<srcT x := by
    rw [Interface.srcT_of_parse hx]
    exact ReliefSelection.sourceT_pos src hx
  exact emitted_sourceRow_error _ _ _ _ (SectionJ.TheoremT.actual_footprint coeffHeight x src hx o ho)
    s0 s nuC _ m0 m (Rat.le_of_lt (massBudget_bounds _ _ ht).1) hs0 hs hm0 hm f g r hr

theorem row_gap_transport1984 (T H : Nat) (hT : 0<T) (actual nominal : Rat)
    (he : Bounded (actual-nominal) (1984*massBudget T (compressionBits H))) :
    (radius (rowGapExponent H)≤nominal → 3*radius (rowGapExponent H)/4<actual) ∧
    (nominal≤-radius (rowGapExponent H) → actual < -(3*radius (rowGapExponent H)/4)) := by
  have hp := (massBudget_bounds T (compressionBits H) hT).1
  have hr := source_row_reserve T H hT
  unfold Bounded at he
  constructor <;> intro hn <;> grind

#print axioms isRow_geometry
#print axioms actual_sourceRow_error
#print axioms row_gap_transport1984
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
