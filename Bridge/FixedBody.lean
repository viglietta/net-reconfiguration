import Bridge.FixedReference
import ConvexUnfolding.Nets.FixedSupport.FixedReferenceSupports
import ConvexUnfolding.Polyhedron.Generator.FixedGuardConstruction

namespace Bridge.FixedReference
open ConvexUnfolding ConvexUnfolding.SectionC
open SectionH.FixedSupport SectionH.FixedSupport.Cert
open SectionI SectionI.Con.RefSem SectionI.ReliefSelection
open SectionI.FixedSupportCompletion SectionJ.Registered
open SectionC.HistoryPlan SectionC.FixedGuardData SectionC.CyclicHistory
open CircuitProgram LiteralStellarBirth LiteralBodyCertificate
open AnalyticCircuit PointwiseEvaluation PointwiseSpatialArea
open FixedGuardConstruction
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 450000

theorem local_eval {f : RFacet HForm} {t : Labels} {v : Nat} {P : Nat → RPt Rat}
    {E : HForm → Rat}
    (a : FacetAt P (f.map E) t) (c : Con.RefSem.IsCorner v t) :
    P v = (choice v t f).map E := by
  unfold choice
  split
  · next e => rw [← e]; exact a.1.symm
  · next na =>
    split
    · next e => rw [← e]; exact a.2.1.symm
    · next nb => rw [← (c.resolve_left na).resolve_left nb]; exact a.2.2.symm

variable (N J T H : Nat)
abbrev shape := fixedPt (Baseline.relief N J T H)

theorem actual {env : List Node} {out : List EFacet}
    (exec : run [] MacroCircuitData.program = some env)
    (history : CyclicHistory.history (MacroCircuitLift.facets env)
      (fixedActions (Baseline.relief N J T H)) = some out) (v : Nat) (hv : v < 901) :
    shape N J T H v = point N J T H v := by
  obtain ⟨lo,hi⟩ := reliefParameter_bounds H
  obtain ⟨fs,_,r,_,eq,_⟩ := height_decomposition env exec _ _ _ _ _ _ lo hi _ history
  obtain ⟨gs,s,rel⟩ := formRun_rel glob vtab macro_ok births_ok _ lo hi
  have same : gs = fs := Option.some.inj (s.symm.trans r)
  subst gs
  obtain ⟨t,read,hit⟩ := picked v hv
  obtain ⟨f,hf,valid⟩ := rel2_get _ _ _ _ _ rel read
  obtain ⟨u,h,corner⟩ := chosen hit valid
  have he : heightRecord v = u := by
    simp only [heightRecord,List.getD_eq_getElem?_getD,h,Option.getD_some]
  have hd : delta H v = (choice v t f).z.d := extract_eq r read hf
  have carry := actual_labelFn env exec _ out history
  rw [eq] at carry
  let E := HForm.eval (1/(T:Rat)) (Baseline.coord 0 J T) (Baseline.coord 1 J T)
    (Baseline.coord 2 J T) (reliefEpsilon N T)
  have step : (fs.map (RFacet.map E))[pick v]? = some (f.map E) := by
    rw [List.getElem?_map,hf]; rfl
  have matched := rel2_getElem _ _ _ _ _ _ carry step read
  apply (local_eval matched hit).trans
  unfold point
  rw [he,hd]
  exact (corner_point glob glob_dx glob_dh _ _ corner _ _ _ _ _).1

theorem fixed (hj : 1 ≤ J) (le : J ≤ T) :
    ∃ (out : List EFacet) (cert : Certificate),
      FixedSupports out ∧ checkBody out = some cert ∧ SemanticBounds out cert ∧
      LabelFn (out.map refFacet) labels14 (shape N J T H) ∧
      (∀ v, v < 901 → shape N J T H v = point N J T H v) ∧
      ∀ s, InDomain cert.domain (s*s) → ∀ f ∈ out,
        PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
        (physicalArea f).eval (s*s) = some (value (s*s) (physicalArea f)) ∧
        0 < value (s*s) (physicalArea f) ∧ IsSpatialArea s f (value (s*s) (physicalArea f)) := by
  obtain ⟨env,out,cert,exec,hist,_,checked,bound,area⟩ :=
    fixed_guard_baseline_spatial_body (Baseline.relief N J T H)
  have support := fixed_supports_of_box env exec _ _ _ _ _ _ _
    (Baseline.in_box N J T H hj le) out hist
  refine ⟨out,cert,support,checked,bound,actual_labelFn env exec _ out hist,
    actual N J T H exec hist,?_⟩
  intro s dom f mem
  obtain ⟨good,e,pos,ok,_⟩ := area s dom f mem
  exact ⟨good,e,pos,ok⟩

open SectionI.H1Cert SectionI.Ext SectionK.Saturation
open MaskAdapter MaskPermutation ExteriorFrame ExteriorRoute DiskPhysical Disk
variable {n : Nat} (I : SingleCut.Instance n)

def guard (w : Nat × Nat) (hw : w ∈ guardWindows) :
    Table N (Padded.T I.problem) where
  j := guardWindows.idxOf w
  hj := List.idxOf_lt_length_of_mem hw
  slots := slot (FixedReference.J I) (Padded.T I.problem)
  target := LoadScale.positive _ _ _
  fourth := rfl
  H z := (shape N (FixedReference.J I) (Padded.T I.problem) H
    (guardVertex (guardSpec (guardWindows.idxOf w)) z)).z
  record := by
    intro z hz
    have bound := h1_guard_vertex_lt _ _ (show guardWindows.idxOf w < 13 from
      List.idxOf_lt_length_of_mem hw) hz
    obtain ⟨_,_,_,_,_,_,exactPt,_⟩ := fixed N (FixedReference.J I) (Padded.T I.problem) H
      (LoadScale.J_positive _ _ _) (LoadScale.J_le _ _ _)
    have step := record H _ bound
    exact ⟨_,_,step.1,step.2,congrArg RPt.z (exactPt _ bound)⟩

variable {M : Mesh} {flags : List Bool} (p : Join M flags) (a : Attach p)

def CornersMatch : Prop :=
  ∀ w, ∀ hw : w ∈ guardWindows,
    let c := copy p a w hw
    let t := guard (frame p).N H I w hw
    ∀ h, MeshValid M → RouteValid M h (traversal M h) → (disk p w).Joined M h →
      ∃ (k : Corners M h) (ord : Nat → Order),
        LinearData t.model c h (ordered c ord k.L) (orderedV c ord k.U) ∧
        digits (2*Padded.count I.problem) ≤ k.d

theorem angles (matchCorners : CornersMatch H I p a) : Angles p a I :=
  fun w hw => ⟨guard _ H I w hw,matchCorners w hw⟩

end
end Bridge.FixedReference
