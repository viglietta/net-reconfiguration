import Bridge.DiskCopies
import Bridge.Baseline
import ConvexUnfolding.Nets.Body.Closed

namespace Bridge.FixedReference
open ConvexUnfolding ConvexUnfolding.SectionC
open SectionH.FixedSupport SectionH.FixedSupport.Cert
open SectionI SectionI.Con.RefSem SectionI.ReliefSelection
open SectionI.FixedSupportCompletion SectionJ.Registered
open SectionC.HistoryPlan SectionC.FixedGuardData SectionC.CyclicHistory
open SectionI.Ext SectionI.H1Cert
set_option maxRecDepth 20000
set_option maxHeartbeats 300000
noncomputable section

def touches (v : Nat) (t : Labels) : Bool :=
  t.1 == v || t.2.1 == v || t.2.2 == v

def pick (v : Nat) := labels14.findIdx (touches v)

def choice (v : Nat) (t : Labels) (f : RFacet HForm) : RPt HForm :=
  if t.1 = v then f.p0 else if t.2.1 = v then f.p1 else f.p2

def extract (v i : Nat) (run : Option (List (RFacet HForm))) (read : Option Labels) : Rat :=
  match run, read with
  | some out, some t =>
    match out[i]? with
    | some f => (choice v t f).z.d
    | none => 0
  | _,_ => 0

def delta (H v : Nat) : Rat :=
  extract v (pick v) (formRun (reliefParameter H)) labels14[pick v]?

theorem extract_eq {v i : Nat} {run : Option (List (RFacet HForm))} {read : Option Labels}
    {out : List (RFacet HForm)} {f : RFacet HForm} {t : Labels}
    (r : run = some out) (h : read = some t) (hf : out[i]? = some f) :
    extract v i run read = (choice v t f).z.d := by
  subst run read
  simp [extract,hf]

theorem picked (v : Nat) (hv : v < 901) :
    ∃ t, labels14[pick v]? = some t ∧ IsCorner v t := by
  obtain ⟨i,t,ht,c⟩ := labels14_cover v hv
  have e : ∃ t ∈ labels14, touches v t = true :=
    ⟨t,List.mem_of_getElem? ht,by simpa [touches,Con.RefSem.IsCorner,or_assoc] using c⟩
  have m := List.findIdx_getElem?_eq_getElem_of_exists e
  refine ⟨_,m,?_⟩
  simpa [touches,Con.RefSem.IsCorner,or_assoc] using List.findIdx_of_getElem?_eq_some m

theorem chosen {v : Nat} {t : Labels} {f : RFacet HForm}
    (hit : IsCorner v t) (h : FacetRel glob vtab f t) :
    ∃ r : VRec, vtab[v]? = some r ∧ CornerRel glob (choice v t f) r := by
  obtain ⟨a,b,c,ha,hb,hc,pa,pb,pc⟩ := h
  unfold choice
  split
  · next e => exact ⟨a,e ▸ ha,pa⟩
  · next na =>
    split
    · next e => exact ⟨b,e ▸ hb,pb⟩
    · next nb =>
      have eq := (hit.resolve_left na).resolve_left nb
      exact ⟨c,eq ▸ hc,pc⟩

theorem record (H v : Nat) (hv : v < 901) :
    vtab[v]? = some (heightRecord v) ∧ DOk glob (heightRecord v) (delta H v) := by
  obtain ⟨lo,hi⟩ := reliefParameter_bounds H
  obtain ⟨out,run,rel⟩ := formRun_rel glob vtab macro_ok births_ok _ lo hi
  obtain ⟨t,read,hit⟩ := picked v hv
  obtain ⟨f,hf,valid⟩ := rel2_get _ _ _ _ _ rel read
  obtain ⟨r,h,corner⟩ := chosen hit valid
  have ok := (corner_point glob glob_dx glob_dh _ _ corner 0 0 0 0 0).2
  have he : heightRecord v = r := by
    simp only [heightRecord,List.getD_eq_getElem?_getD,h,Option.getD_some]
  have eq : delta H v = (choice v t f).z.d := extract_eq run read hf
  exact ⟨he.symm ▸ h,he.symm ▸ (eq.symm ▸ ok : DOk glob r (delta H v))⟩

def slot (J T i : Nat) : Rat :=
  if i = 3 then 1 / (T:Rat) else Baseline.coord i J T

def point (N J T H v : Nat) := (heightRecord v).pt glob
  (1 / (T:Rat)) (Baseline.coord 0 J T) (Baseline.coord 1 J T) (Baseline.coord 2 J T)
  (reliefEpsilon N T) (delta H v)

def table (N J T H j : Nat) (pos : 1 ≤ T) (hj : j < 13) : Disk.Table N T where
  j := j
  hj := hj
  slots := slot J T
  target := pos
  fourth := rfl
  H z := (point N J T H (guardVertex (guardSpec j) z)).z
  record := by
    intro w hw
    have step := record H _ (h1_guard_vertex_lt j w hj hw)
    exact ⟨_,_,step.1,step.2,rfl⟩

open ConvexUnfolding.SectionK.Saturation
variable {n : Nat} (I : SingleCut.Instance n)
def J := LoadScale.J (Padded.M I.problem) (Padded.A I.problem) (Padded.h I.problem)

theorem split : Padded.T I.problem = (64 * Padded.h I.problem + 1) * J I :=
  LoadScale.factor _ _ _

def installed (N H : Nat) (w : Nat × Nat) (hw : w ∈ guardWindows) :
    Disk.Table N (Padded.T I.problem) :=
  table N (J I) _ H (guardWindows.idxOf w) (LoadScale.positive _ _ _)
    (List.idxOf_lt_length_of_mem hw)

end
end Bridge.FixedReference
