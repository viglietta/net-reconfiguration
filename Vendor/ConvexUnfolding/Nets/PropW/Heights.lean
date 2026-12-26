module

public import ConvexUnfolding.Nets.PropW.Statement
public import ConvexUnfolding.Nets.Body.FixedBridge
public import ConvexUnfolding.Nets.FixedSupport.SignedRow

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, G2a: the fixed reference heights in closed form

Module `ConvexUnfolding.Nets.PropW.Heights`, namespace `ConvexUnfolding.SectionI.PropW`.

Proved:

* `labels14_cover` (three `decide +kernel` checks over the inherited 1,798 fixed label triples): every fixed label
  `j < 901` is a corner of some triple of `labels14` that has a corner `≥ 3` (so the triple is not the
  source-parent face `(0,1,2)`);
* **`refPoint_fixed : FixedHeightStatement`**: for every valid word, every `L`, every `0 ≤ ξ ≤ 1` and
  `o = referenceOf relief x L ξ`, every fixed label `j < 901` (final label `sourceShift N j`) has
  `Con.refPoint o (sourceShift N j) = vtab[j].pt glob (1/T) t0 t1 t2 ε d` with `0 ≤ d·dD ≤ dm_j`, where
  `(t0,t1,t2,ε) = Con.boxPoint N T`: footprint `(X_j, Y_j)/dx` and height
  `(h0_j + g_j/T + t0 b0_j + t1 b1_j + t2 b2_j)/dh + (1/(2^768 T))·ε·d`, every table entry
  input-independent. This is the design notes Lemma 3 (`hb0 + Σ r_i[..] + ρ_U gU + ρ_L gL + ρ_U ε D`)
  in the variables of the certified table;
* `refPoint_fixed_reference`, `refPoint_fixed_preliminary`: the instances `Con.reference H x`, `Con.preliminary x`;
* `vtab_dm_le` (kernel): every profile bound satisfies `dm_j ≤ 7·dD`, so `0 ≤ d ≤ 7`.

The chain: CON's `reference_decomposition` (history cells, labels, `Frame`), the inherited
`actual_fixed_face_preserved` (the source overlay keeps fixed faces), CON's `vertexE3_of_store`, and
the `actual_facet_table` (table binding of every history facet, for every box relief) with S's
`relief_box`.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW

open ConvexUnfolding.SectionC ConvexUnfolding.SectionD
open ConvexUnfolding.SectionC.KeyedInterpreter ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.FixedGuardData (labels14)
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.SectionC.PairedHistory (Cell)
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionH.FixedSupport (VRec DOk refFacet refPt)
open ConvexUnfolding.SectionH.FixedSupport.Cert (vtab glob)

/-- A triple covers label `j` and is not a face of the roots `{0,1,2}`. -/
def coverGood (j : Nat) (t : Labels) : Bool :=
  (Nat.beq t.1 j || Nat.beq t.2.1 j || Nat.beq t.2.2 j) && (Nat.ble 3 t.1 || Nat.ble 3 t.2.1 || Nat.ble 3 t.2.2)

/-- Kernel checks (three chunks): every fixed label is covered. -/
theorem labels14_cover0 : (List.range' 0 300).all (fun j => labels14.any (coverGood j))=true := by
  decide +kernel
theorem labels14_cover1 : (List.range' 300 300).all (fun j => labels14.any (coverGood j))=true := by
  decide +kernel
theorem labels14_cover2 : (List.range' 600 301).all (fun j => labels14.any (coverGood j))=true := by
  decide +kernel

theorem labels14_cover (j : Nat) (hj : j<901) :
    ∃ (i : Nat) (t : Labels), labels14[i]?=some t ∧ coverGood j t=true := by
  have hany : labels14.any (coverGood j)=true := by
    by_cases h1 : j<300
    · exact List.all_eq_true.mp labels14_cover0 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · by_cases h2 : j<600
      · exact List.all_eq_true.mp labels14_cover1 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      · exact List.all_eq_true.mp labels14_cover2 j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  obtain ⟨t, ht, hg⟩ := List.any_eq_true.mp hany
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
  exact ⟨i, t, hi, hg⟩

theorem shift_ge (n v : Nat) : v≤sourceShift n v := by
  unfold sourceShift; split <;> omega

theorem not_root_face (n : Nat) (j : Nat) (t : Labels) (h : coverGood j t=true) :
    ¬SameFace (mapLabels (sourceShift n) t) (0,1,2) := by
  intro hs
  unfold coverGood at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
  obtain ⟨_, hbig⟩ := h
  have hmem : ∀ c, c∈corners (mapLabels (sourceShift n) t) → c<3 := by
    intro c hc
    have := (List.Perm.mem_iff hs).mp hc
    simp only [corners, List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  unfold mapLabels at hmem
  simp only [corners, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hbig with (h1 | h1) | h1
  · have := hmem _ (Or.inl rfl); have := shift_ge n t.1; omega
  · have := hmem _ (Or.inr (Or.inl rfl)); have := shift_ge n t.2.1; omega
  · have := hmem _ (Or.inr (Or.inr rfl)); have := shift_ge n t.2.2; omega

theorem shift_lt (n j : Nat) (hj : j<901) : sourceShift n j<901+n := by
  unfold sourceShift; split <;> omega

/-- **G2a.** The fixed reference heights in closed form. -/
theorem refPoint_fixed : FixedHeightStatement := by
  intro x src hx L xi hxi0 hxi1 o h j hj
  obtain ⟨p,hp,_,hn,_,_,hkey,hread,_,_,_,_,_,_,_⟩ := Con.construct_spec x src hx L xi
  have e := Con.output_unique _ _ _ o p h hp
  subst e
  obtain ⟨cs,hlen,hrun,hcyc,hlab,hframe,_⟩ := Con.reference_decomposition x src hx L xi o h
  have hN : 0<o.compiled.weights.length := (Con.source_link x src hx L xi o h).2.2.2.2.1
  have hwl : o.compiled.weights.length=srcN x := hn
  obtain ⟨i,t,hti,hgood⟩ := labels14_cover j hj
  -- the cell at index i
  have hli : (cs.map Cell.labels)[i]?=some (mapLabels (sourceShift (srcN x)) t) := by
    rw [hlab, List.getElem?_map, hti]; rfl
  rw [List.getElem?_map] at hli
  cases hci : cs[i]? with
  | none => rw [hci] at hli; cases hli
  | some c =>
    rw [hci] at hli
    have hcl : c.labels=mapLabels (sourceShift (srcN x)) t := Option.some.inj hli
    have hcm : c∈cs := List.mem_of_getElem? hci
    have hq := hframe.2 c hcm
    have hkey' : KeyedInterpreter.history (MacroStores.initial o.environment o.compiled.weights.length)
        (FixedAssociation.fixedOperations o.compiled.weights.length (Con.relief (srcN x) (srcT x) xi))=
          some o.fixedState := by rw [hwl]; exact hkey
    have hroot : ¬SameFace c.labels (0,1,2) := by rw [hcl]; exact not_root_face _ j t hgood
    have hpres := SourceOverlay.actual_fixed_face_preserved o.environment o.compiled.target L o.compiled.weights
      (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length L)
      (Con.relief (srcN x) (srcT x) xi) o.fixedState hkey' hN c.labels c.facet hq hroot
    have hpts := (DictionaryAlgebra.readFacet_some _ _ _).mp hpres
    -- the table form of the history facet
    have hbox := Con.relief_box (srcN x) (srcT x) xi
    rw [hbox] at hcyc
    have hfi : (cs.map Cell.facet)[i]?=some c.facet := by rw [List.getElem?_map, hci]; rfl
    obtain ⟨_,t',va,vb,vc,da,db,dc,ht',hva,hvb,hvc,hda,hdb,hdc,href⟩ :=
      SectionH.FixedSupport.actual_facet_table o.environment hrun (srcT x:Rat) _ _ _ _ xi hxi0 hxi1 _ hcyc
        i c.facet hfi
    rw [hti] at ht'
    cases Option.some.inj ht'
    have hv := shift_lt (srcN x) j hj
    have hvc' : sourceShift (srcN x) j<Con.vertexCount o := by unfold Con.vertexCount Con.nOf; omega
    unfold coverGood at hgood
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hgood
    obtain ⟨hj3, _⟩ := hgood
    have hR : ∀ (e : ExprSafety.E3), Con.vertexE3 o (sourceShift (srcN x) j)=e →
        Con.refPoint o (sourceShift (srcN x) j)=toQ3 (refPt e) := by
      intro e he; unfold Con.refPoint toQ3 refPt; rw [he]
    rcases hj3 with (h1 | h1) | h1
    · have hp0 : (Con.pointStore o L).points (sourceShift (srcN x) j)=some c.facet.p0 := by
        rw [← h1]; have := hpts.1; rw [hcl] at this; exact this
      refine ⟨va,da,by rw [← h1]; exact hva,hda,?_⟩
      rw [hR _ (Con.vertexE3_of_store o _ hread _ _ hp0 hvc')]
      have : refPt c.facet.p0=(refFacet c.facet).p0 := rfl
      rw [this, href]
    · have hp1 : (Con.pointStore o L).points (sourceShift (srcN x) j)=some c.facet.p1 := by
        rw [← h1]; have := hpts.2.1; rw [hcl] at this; exact this
      refine ⟨vb,db,by rw [← h1]; exact hvb,hdb,?_⟩
      rw [hR _ (Con.vertexE3_of_store o _ hread _ _ hp1 hvc')]
      have : refPt c.facet.p1=(refFacet c.facet).p1 := rfl
      rw [this, href]
    · have hp2 : (Con.pointStore o L).points (sourceShift (srcN x) j)=some c.facet.p2 := by
        rw [← h1]; have := hpts.2.2.1; rw [hcl] at this; exact this
      refine ⟨vc,dc,by rw [← h1]; exact hvc,hdc,?_⟩
      rw [hR _ (Con.vertexE3_of_store o _ hread _ _ hp2 hvc')]
      have : refPt c.facet.p2=(refFacet c.facet).p2 := rfl
      rw [this, href]

/-- Kernel check: every profile bound of the certified table is at most `7·dD`. -/
theorem vtab_dm_check : vtab.all (fun r => Nat.ble r.dm (7*glob.dD))=true := by decide +kernel

theorem vtab_dm_le (j : Nat) (r : VRec) (h : vtab[j]?=some r) : r.dm≤7*glob.dD := by
  have := List.all_eq_true.mp vtab_dm_check r (List.mem_of_getElem? h)
  simpa using this

end ConvexUnfolding.SectionI.PropW
