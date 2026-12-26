import Bridge.FixedPhysical

namespace Bridge.FixedPhysical
open ConvexUnfolding BinaryTarget RationalArea SectionC SectionI
open LiteralStellarBirth LiteralBodyCertificate HistoryPlan FixedGuardData ReferenceOrderChecks
open ExprSafety PointwiseEvaluation PointwiseSpatialArea AnalyticCircuit
open SectionH.CountingExterior.ExteriorMesh (F0 extFaces0 lengths_ok)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 250000

theorem turn (i : Nat) (hi : i < 1797) :
    F0 i = rotateLabels (rowAt (i+1)).2 (terminalAt (index i)) := by
  have hj : i+1 < 1798 := by omega
  have read : ReferenceOrderData.referenceArray.toList[i+1]? = some (referenceAt (i+1)) :=
    ReferenceEmission.reference_lookup ⟨i+1,hj⟩
  rw [F0,extFaces0,List.getD_eq_getElem?_getD,List.getElem?_drop,Nat.add_comm 1 i,read]
  exact (row_valid (i+1) hj).2.2.2.2

theorem terminal (i : Nat) (hi : i < 1797) :
    labels14[index i]? = some (terminalAt (index i)) ∧
    (terminalAt (index i)).1 < 901 ∧ (terminalAt (index i)).2.1 < 901 ∧
    (terminalAt (index i)).2.2 < 901 := by
  have lt : index i < 1798 := (row_valid (i+1) (by omega)).1
  refine ⟨ReferenceEmission.terminal_lookup ⟨index i,lt⟩,?_⟩
  have len : i < extFaces0.length := by rw [lengths_ok.2.2.1]; exact hi
  have hm : F0 i ∈ Val.baseFaces := by
    rw [F0,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem len,Option.getD_some]
    exact List.getElem_mem len
  have valid := Val.base_le _ hm
  rw [turn i hi] at valid
  cases hr : (rowAt (i+1)).2 <;> simp only [hr,rotateLabels] at valid <;> omega

private theorem rotate_tri (P : Nat → Q3) (t : Labels) (r : CyclicHistory.Turn) :
    Val.tri (P (rotateLabels r t).1) (P (rotateLabels r t).2.1) (P (rotateLabels r t).2.2) =
      Val.tri (P t.1) (P t.2.1) (P t.2.2) := by
  cases r
  · rfl
  · exact (Val.tri_swap23 _ _ _).trans (Val.tri_swap12 _ _ _)
  · exact (Val.tri_swap12 _ _ _).trans (Val.tri_swap23 _ _ _)

private theorem spatial {s a : Rat} {f : EFacet} (sq : IsSpatialArea s f a) :
    (2*a)*(2*a) = Val.tri (Val.scaleZ s (f.p0.value (s*s)))
      (Val.scaleZ s (f.p1.value (s*s))) (Val.scaleZ s (f.p2.value (s*s))) := by
  have h := sq.2
  simp only [EFacet.value,Val.physicalPoint_sub] at h
  exact h

private theorem from_read (flags : List Bool) (phys : List Q3) (k : Nat) (v : Nat → E3)
    (atPoint : ∀ j, j < 901 → pointAt phys (HullLabels.shift flags j) =
      Val.scaleZ (Con.squeezeOf k) ((v j).value (GuardErrors.t k)))
    (i : Nat) (hi : i < 1797) (f : EFacet)
    (ea : v (terminalAt (index i)).1 = f.p0)
    (eb : v (terminalAt (index i)).2.1 = f.p1)
    (ec : v (terminalAt (index i)).2.2 = f.p2)
    (u : Rat) (pos : 0 < u) (sq : IsSpatialArea (Con.squeezeOf k) f u) :
    HullTriangles.Exact phys (HullTriangles.ext flags i) (2*u) := by
  obtain ⟨_,a,b,c⟩ := terminal i hi
  refine ⟨Rat.mul_pos (by decide +kernel) pos,?_⟩
  simp only [HullTriangles.ext,turn i hi]
  rw [rotate_tri (fun j => pointAt phys (HullLabels.shift flags j)) (terminalAt (index i))]
  rw [atPoint _ a,atPoint _ b,atPoint _ c,ea,eb,ec]
  exact spatial sq

variable (N J T H : Nat)

private theorem vertices (i : Nat) (hi : i < 1797) (f : EFacet)
    (hf : (facets N J T H)[index i]? = some f) :
    vertex N J T H (terminalAt (index i)).1 = f.p0 ∧
    vertex N J T H (terminalAt (index i)).2.1 = f.p1 ∧
    vertex N J T H (terminalAt (index i)).2.2 = f.p2 := by
  obtain ⟨hq,a,b,c⟩ := terminal i hi
  obtain ⟨st,labels⟩ := history N J T H
  have lookup := read N J T H (i := index i) (q := terminalAt (index i)) (f := f) labels hf hq
  obtain ⟨x,y,z,_⟩ := (DictionaryAlgebra.readFacet_some st (terminalAt (index i)) f).mp lookup
  exact ⟨Option.some.inj ((stored N J T H labels _ a).symm.trans x),
    Option.some.inj ((stored N J T H labels _ b).symm.trans y),
    Option.some.inj ((stored N J T H labels _ c).symm.trans z)⟩

private theorem area_read {k : Nat} {fs : List EFacet}
    (len : fs.length = 1798)
    (areas : ∀ f ∈ fs, 0 < value (GuardErrors.t k) (physicalArea f) ∧
      IsSpatialArea (Con.squeezeOf k) f (value (GuardErrors.t k) (physicalArea f)))
    (i : Nat) (hi : i < 1797) :
    ∃ f, fs[index i]? = some f ∧
    ∃ u, areaAt fs k i = 2*u ∧ 0 < u ∧ IsSpatialArea (Con.squeezeOf k) f u := by
  have bound : index i < 1798 := (row_valid (i+1) (by omega)).1
  have lt : index i < fs.length := by rw [len]; exact bound
  have h : ∃ f, fs[index i]? = some f := ⟨_,List.getElem?_eq_getElem lt⟩
  obtain ⟨f,hf⟩ := h
  obtain ⟨pos,sq⟩ := areas f (List.mem_of_getElem? hf)
  refine ⟨f,hf,value (GuardErrors.t k) (physicalArea f),?_,pos,sq⟩
  rw [areaAt,hf]

private theorem area_value {k : Nat} (hd : (cert N J T H).domain ≤ 2*k)
    (i : Nat) (hi : i < 1797) :
    ∃ f, (facets N J T H)[index i]? = some f ∧
    ∃ u, area N J T H k i = 2*u ∧ 0 < u ∧ IsSpatialArea (Con.squeezeOf k) f u := by
  obtain ⟨_,_,len,_,_,areas⟩ := specification N J T H
  have dom : InDomain (cert N J T H).domain (GuardErrors.t k) := by
    refine ⟨Rat.le_of_lt (GuardErrors.t_pos k),?_⟩
    rw [GuardErrors.t_eq]; exact DyadicBounds.radius_mono _ _ hd
  exact area_read (k := k) (fs := facets N J T H) len (areas (Con.squeezeOf k) dom) i hi

theorem exterior {k : Nat} (hd : (cert N J T H).domain ≤ 2*k)
    (flags : List Bool) (phys : List Q3)
    (atPoint : ∀ v, v < 901 → pointAt phys (HullLabels.shift flags v) =
      Val.scaleZ (Con.squeezeOf k) (point N J T H k v))
    (i : Nat) (hi : i < 1797) :
    HullTriangles.Exact phys (HullTriangles.ext flags i) (area N J T H k i) := by
  obtain ⟨f,hf,u,eq,pos,sq⟩ := area_value N J T H hd i hi
  obtain ⟨ea,eb,ec⟩ := vertices N J T H i hi f hf
  rw [eq]
  exact from_read flags phys k (vertex N J T H) atPoint i hi f ea eb ec u pos sq

end
end Bridge.FixedPhysical
