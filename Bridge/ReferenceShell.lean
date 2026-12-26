import Bridge.SupportRow

namespace Bridge.Chart
open ConvexUnfolding SectionC SectionD RationalArea
open SectionH.FixedSupport SectionH.FixedSupport.Cert
open SectionI SectionI.Con.RefSem SectionI.FixedSupportCompletion SectionI.Val
open SectionC.HistoryPlan SectionC.FixedGuardData LiteralStellarBirth
open SourceReferenceGradients SourceCurvatureCycle SourceFanReferenceSupport
open PointwiseStellarAlgebra SingleCut Padded GuardReady Lean.Grind
set_option maxRecDepth 15000
set_option maxHeartbeats 730000
noncomputable section
variable {n : Nat} (I : Instance n) (p q H : Nat)
open ReferenceOrderChecks ReferenceOrderData ReferenceEmission CyclicHistory
open SectionH.CountingExterior.ExteriorMesh (F0 extFaces0)
open Chain HullLabels HullTriangles

theorem order_at (i : Nat) (hi : i < 1797) :
    let j : Fin 1798 := ⟨1+i,by omega⟩
    F0 i = rotateLabels (turn j) (terminalAt (forward j).val) := by
  intro j
  have look := reference_lookup j
  change referenceArray.toList[1+i]? = some (referenceAt j.val) at look
  have k : extFaces0[i]? = some (referenceAt j.val) := by
    rw [extFaces0,List.getElem?_drop]
    exact look
  rw [F0,List.getD_eq_getElem?_getD,k,Option.getD_some]
  exact (row_valid j.val j.isLt).2.2.2.2

theorem f0_range (i : Nat) (hi : i < 1797) :
    (F0 i).1 < 901 ∧ (F0 i).2.1 < 901 ∧ (F0 i).2.2 < 901 := by
  have ok : Ext.faceOK i (F0 i) = true := Ext.faceOK_at i hi
  unfold Ext.faceOK at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2⟩

variable {out : List EFacet} {L : Nat}

theorem facet_read (lab : labelled I H out) {i : Nat} {f : EFacet}
    (hi : i < 1797) (j : Fin 1798) (hj : j.val = 1+i)
    (atF : out[(forward j).val]? = some f) :
    FacetAt (profile I H) (refFacet (rotate (turn j) f)) (F0 i) := by
  have mapped : (out.map refFacet)[(forward j).val]? = some (refFacet f) := by
    rw [List.getElem?_map,atF]; rfl
  have relation := rel2_getElem _ _ _ _ _ _ lab mapped (terminal_lookup (forward j))
  have e : F0 i = rotateLabels (turn j) (terminalAt (forward j).val) := by
    rw [show j = (⟨1+i,by omega⟩ : Fin 1798) from Fin.ext hj]
    exact order_at i hi
  rw [e,refFacet_rotate]
  exact facetAt_rotate _ _ _ _ relation

theorem read_triangle {i : Nat} {f : EFacet} (hi : i < 1797)
    (h : FacetAt (profile I H) (refFacet f) (F0 i)) :
    (f.value 0).p0 = atFixed I p q H (F0 i).1 ∧
    (f.value 0).p1 = atFixed I p q H (F0 i).2.1 ∧
    (f.value 0).p2 = atFixed I p q H (F0 i).2.2 := by
  obtain ⟨i0,i1,i2⟩ := f0_range i hi
  obtain ⟨a,b,c⟩ := value_corners f
  rw [a,b,c,h.1,h.2.1,h.2.2,fixed_value I p q H i0,fixed_value I p q H i1,
    fixed_value I p q H i2]
  exact ⟨rfl,rfl,rfl⟩

theorem projected (i : Nat) (hi : i < 1797) :
    Faces.orient (atFixed I p q H (F0 i).1) (atFixed I p q H (F0 i).2.1)
      (atFixed I p q H (F0 i).2.2) ≠ 0 := by
  have e (v : Nat) (hv : v < 901) : Faces.xy (atFixed I p q H v) = Fib.G4.pt v :=
    (Cuts.reference p q (count I.problem) H I v hv).1
  obtain ⟨a,b,c⟩ := f0_range i hi
  rw [Faces.orient,e _ a,e _ b,e _ c]
  exact Cuts.exterior i hi

theorem shell_row (fine : Precision I.problem p q L)
    (support : FixedSupports out) (lab : labelled I H out)
    (cross : ∀ i f, out[i]? = some f → 1 ≤ i → ∀ v ∈ Sequence.order I.problem,
      signedSide (f.value 0) (Patch.point I.problem p q v) < 0)
    (i : Nat) (hi : i < 1797) :
    let t := ext (Sequence.flags I.problem) i
    StrictTri (table I p q H) t.1 t.2.1 t.2.2 := by
  intro t
  let j : Fin 1798 := ⟨1+i,by omega⟩
  have lt : (forward j).val < out.length := by rw [support.1]; exact (forward j).isLt
  let f := out[(forward j).val]
  have atF : out[(forward j).val]? = some f := List.getElem?_eq_getElem lt
  have verts := read_triangle I p q H hi (facet_read I H lab hi j rfl atF)
  have pos := projected I p q H i hi
  apply row I p q H fine support lab ((rotate (turn j) f).value 0) _ _ _
    ((HullTriangles.corners _).2 i hi) verts
  · rw [verts.1,verts.2.1,verts.2.2]
    exact pos
  · intro u hu
    apply fixed_cell_support out support ((Sequence.order I.problem).map (Patch.point I.problem p q))
      _ (forward j).val (forward_ne_zero j (by unfold j; simp)) f atF (turn j) u (List.mem_append.mp hu)
    intro k g hg hk z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact cross _ _ hg hk v hv

theorem supports (fine : Precision I.problem p q L) :
    Supports (Sequence.flags I.problem) (table I p q H) := by
  obtain ⟨out,_,support,_,_,lab,_,s,_⟩ := Roof.exterior I H fine
  exact ⟨fun _ m => upper_row I p q H fine support lab m,
    shell_row I p q H fine support lab s⟩

end
end Bridge.Chart
