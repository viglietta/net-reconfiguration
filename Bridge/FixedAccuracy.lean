import Bridge.FixedPhysical

namespace Bridge.FixedPhysical
open ConvexUnfolding RationalArea SectionC SectionI SectionH.FixedSupport
open LiteralStellarBirth LiteralBodyCertificate HistoryPlan FixedGuardData
open ExprSafety PointwiseEvaluation AnalyticCircuit Con.RefSem DyadicBounds
open SectionH.FixedSupport.Cert
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 120000

private theorem selected_ref {v : Nat} {q : Labels} {f : EFacet} {e : E3} {P : Nat → RPt Rat}
    (key : Con.cornerOf v q f = some e) (face : FacetAt P (refFacet f) q) :
    refPt e = P v := by
  unfold Con.cornerOf at key
  split at key
  · next h => rw [← Option.some.inj key,←h]; exact face.1
  · split at key
    · next h => rw [← Option.some.inj key,←h]; exact face.2.1
    · split at key
      · next h => rw [← Option.some.inj key,←h]; exact face.2.2
      · contradiction

private theorem jet_of {r : Nat → Rat} {fs : List EFacet} {d : List CircuitProgram.Node}
    {v : Nat} {e : E3}
    (exec : CircuitProgram.run [] MacroCircuitData.program = some d)
    (hist : CyclicHistory.history (MacroCircuitLift.facets d)
      (fixedActions r) = some fs)
    (pick : ∃ f, fs[FixedReference.pick v]? = some f ∧
      ∃ q, labels14[FixedReference.pick v]? = some q ∧ Con.cornerOf v q f = some e) :
    refPt e = fixedPt r v := by
  have labels := actual_labelFn d exec r fs hist
  obtain ⟨f,hf,q,hq,key⟩ := pick
  have found : (fs.map refFacet)[FixedReference.pick v]? = some (refFacet f) := by
    rw [List.getElem?_map,hf]; rfl
  exact selected_ref key (rel2_getElem _ _ _ _ _ _ labels found hq)

variable (N J T H : Nat)

theorem jet (v : Nat) (hv : v < 901) :
    refPt (vertex N J T H v) = FixedReference.shape N J T H v := by
  obtain ⟨exec,hist,_⟩ := specification N J T H
  exact jet_of (d := env) (r := Baseline.relief N J T H) (fs := facets N J T H)
    exec hist (selected N J T H v hv)

theorem domain {k : Nat} (hd : (cert N J T H).domain ≤ 2*k) :
    InDomain (cert N J T H).domain (GuardErrors.t k) :=
  ⟨Rat.le_of_lt (GuardErrors.t_pos k),by rw [GuardErrors.t_eq]; exact radius_mono _ _ hd⟩

theorem near {k A : Nat} (hd : (cert N J T H).domain ≤ 2*k) (ha : (cert N J T H).error ≤ A)
    (v : Nat) (hv : v < 901) :
    Val.VBounded (sub3 (point N J T H k v) (toQ3 (FixedReference.shape N J T H v)))
      (GuardErrors.deviation A k) := by
  obtain ⟨_,_,_,_,bounds,_⟩ := specification N J T H
  obtain ⟨f,hf,q,_,key⟩ := selected N J T H v hv
  obtain ⟨x,y,z⟩ := Con.coordinate_of_corner _ _ (List.mem_of_getElem? hf) _
    (Con.cornerOf_corner q f v _ key)
  have hu := domain N J T H hd
  have b := Con.bounded_of_coordinate _ _ bounds _ hu
  rw [← jet N J T H v hv]
  refine Val.vbounded_mono (M := power (cert N J T H).error * GuardErrors.t k * GuardErrors.t k)
    ⟨(b _ x).2,(b _ y).2,(b _ z).2⟩ ?_
  rw [Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right (power_mono _ _ ha) (Rat.mul_nonneg hu.1 hu.1)

private theorem qeq {a b : Q3} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a; cases b; simp_all

open SingleCut
variable {n : Nat} (I : Instance n) (p q : Nat)

theorem chart_shift (v : Nat) (hv : v < 901) :
    GuardReady.chart I p q H (HullLabels.shift (Sequence.flags I.problem) v) =
      toQ3 (FixedReference.shape (Padded.count I.problem) (FixedReference.J I) (Padded.T I.problem) H v) := by
  obtain ⟨pos,height⟩ := Chain.Cuts.reference p q (Padded.count I.problem) H I v hv
  obtain ⟨exec,hist,_⟩ := specification (Padded.count I.problem) (FixedReference.J I)
    (Padded.T I.problem) H
  have eq := FixedReference.actual _ _ _ _ exec hist v hv
  obtain ⟨lookup,_⟩ := FixedReference.record H v hv
  refine qeq ?_ ?_ height
  · have e := congrArg Prod.fst pos
    dsimp only [GuardTransfer.xy] at e
    rw [GuardReady.chart,e,eq]
    simp only [Ext.fpPt,Ext.fpX,List.getD_eq_getElem?_getD,lookup,Option.getD_some,
      toQ3,FixedReference.point,VRec.pt,Rat.div_def,Rat.one_mul]
  · have e := congrArg Prod.snd pos
    dsimp only [GuardTransfer.xy] at e
    rw [GuardReady.chart,e,eq]
    simp only [Ext.fpPt,Ext.fpY,List.getD_eq_getElem?_getD,lookup,Option.getD_some,
      toQ3,FixedReference.point,VRec.pt,Rat.div_def,Rat.one_mul]

end
end Bridge.FixedPhysical
