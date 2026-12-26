module

public import ConvexUnfolding.Nets.Heights.Layout
public import ConvexUnfolding.Nets.Heights.FootprintData
public import ConvexUnfolding.Nets.FixedSupport.CertTable

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# M3b: every layout triangle of a decoded state is nondegenerate (given the footprint points)

Module `ConvexUnfolding.Nets.Heights.Nondegenerate`,
namespace `ConvexUnfolding.SectionI.Ext`.

The footprint points are those of the certified vertex table: label `w < 901` has
`fpPt w = (x/dx, y/dx)` with `x, y` the integer fields of `Cert.vtab[w]` and `dx = Cert.glob.dx`.
`FootprintAt P N` says that `P` places the source-free labels `sourceShift N w` there; this is
the hypothesis `FootprintPoints` that REF owns (`refP (preliminary x)` at non-source labels
is the fixed footprint).
Kernel checks (`decide +kernel`, Bool checkers on integer literals, two-level table lookups):
* `tab_ok`: the generated table `fpChunks` (`ConvexUnfolding.Nets.Heights.FootprintData`) equals `Cert.vtab` on the
  `(x, y)` fields;
* `faces_ok`: every face of `extFaces0` has corners `< 901`, the 561 upper faces have positive
  and the 1236 lower faces negative footprint determinant;
* `rims_ok'`: the six rim hinges have distinct footprint endpoints.

Proved:
* `layout_det_pos` (M3b): if `FootprintAt P N` and `decode N e = true`, then every one of the
  1797 layout triangles of `layoutOf P N e` (exactly the triangle tested by X's `x1Of`) has
  positive determinant. Upper faces keep their footprint triangle; a lower face is the rim
  reflection of its footprint triangle (`lower_face_layout`), and a reflection reverses the
  sign (`reflect_det`).
* `preliminary_layout_det_pos`: the same for `refP (Con.preliminary x)`, under `FootprintVtab x`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionI.Interface (W srcN)

/-! ## 1. The footprint points and the hypothesis -/

def vdflt : VRec := ⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,0⟩
def fpX (w : Nat) : Int := (Cert.vtab.getD w vdflt).x.val
def fpY (w : Nat) : Int := (Cert.vtab.getD w vdflt).y.val
/-- The footprint point of the template label `w`. -/
def fpPt (w : Nat) : Q2 := ((fpX w : Rat)/(Cert.glob.dx : Rat), (fpY w : Rat)/(Cert.glob.dx : Rat))

/-- `P` places every source-free label `sourceShift N w` (`w < 901`) at its footprint point. -/
def FootprintAt (P : Nat → Q2) (N : Nat) : Prop :=
  ∀ w, w<901 → P (SectionC.FixedGuardConstruction.sourceShift N w)=fpPt w

/-- The footprint hypothesis for the preliminary reference of `x`. -/
def FootprintVtab (x : W) : Prop :=
  ∀ o, Con.preliminary x=some o → FootprintAt (refP o) (srcN x)

/-! ## 2. Kernel checks -/

def fpLook (w : Nat) : Int × Int := (fpChunks.getD (w/53) []).getD (w%53) (0,0)

def tabCheck : Nat → List VRec → Bool
  | _, [] => true
  | k, v::vs => (fpLook k==(v.x.val, v.y.val)) && tabCheck (k+1) vs

def ldet (a b c : Int × Int) : Int := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

def faceOK (q : Nat) (t : Tri) : Bool :=
  decide (t.1<901) && decide (t.2.1<901) && decide (t.2.2<901) &&
  (if q<561 then decide (0<ldet (fpLook t.1) (fpLook t.2.1) (fpLook t.2.2))
   else decide (ldet (fpLook t.1) (fpLook t.2.1) (fpLook t.2.2)<0))

def facesCheck : Nat → List Tri → Bool
  | _, [] => true
  | k, t::ts => faceOK k t && facesCheck (k+1) ts

def rimOK (a : Nat) : Bool :=
  decide ((rimEdge a).1<285) && decide ((rimEdge a).2<285) && !(fpLook (rimEdge a).1==fpLook (rimEdge a).2)

theorem tab_ok : tabCheck 0 Cert.vtab=true := by decide +kernel
theorem faces_ok : facesCheck 0 extFaces0=true := by decide +kernel
theorem rims_ok' : (List.range 6).all rimOK=true := by decide +kernel
theorem dx_pos : 0<Cert.glob.dx := by decide +kernel

theorem tabCheck_spec : ∀ (l : List VRec) (k : Nat), tabCheck k l=true →
    ∀ i (h : i<l.length), fpLook (k+i)=(l[i].x.val, l[i].y.val)
  | [], _, _, i, h => absurd h (Nat.not_lt_zero i)
  | v::vs, k, hc, i, h => by
    simp only [tabCheck,Bool.and_eq_true,beq_iff_eq] at hc
    cases i with
    | zero => simpa using hc.1
    | succ i =>
      have := tabCheck_spec vs (k+1) hc.2 i (by simp at h; omega)
      rw [show k+(i+1)=k+1+i by omega,this]; rfl

theorem facesCheck_spec : ∀ (l : List Tri) (k : Nat), facesCheck k l=true →
    ∀ i (h : i<l.length), faceOK (k+i) l[i]=true
  | [], _, _, i, h => absurd h (Nat.not_lt_zero i)
  | t::ts, k, hc, i, h => by
    simp only [facesCheck,Bool.and_eq_true] at hc
    cases i with
    | zero => simpa using hc.1
    | succ i =>
      have := facesCheck_spec ts (k+1) hc.2 i (by simp at h; omega)
      rw [show k+(i+1)=k+1+i by omega]; simpa using this

theorem fpLook_eq (w : Nat) (hw : w<Cert.vtab.length) : fpLook w=(fpX w, fpY w) := by
  have := tabCheck_spec Cert.vtab 0 tab_ok w hw
  rw [Nat.zero_add] at this
  rw [this]
  unfold fpX fpY
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hw]; rfl

theorem vtab_length_ge : 901≤Cert.vtab.length := by decide +kernel

/-! ## 3. Rational determinants of footprint triangles -/

theorem fpPt_det (a b c : Nat) (ha : a<901) (hb : b<901) (hc : c<901) :
    det2 (sub2 (fpPt b) (fpPt a)) (sub2 (fpPt c) (fpPt a))*((Cert.glob.dx : Rat)*(Cert.glob.dx : Rat))=
      ((ldet (fpLook a) (fpLook b) (fpLook c) : Int) : Rat) := by
  rw [fpLook_eq a (by have := vtab_length_ge; omega),fpLook_eq b (by have := vtab_length_ge; omega),
    fpLook_eq c (by have := vtab_length_ge; omega)]
  unfold ldet fpPt
  simp only [sub2_def,det2_def,Rat.intCast_sub,Rat.intCast_mul]
  have hD : (Cert.glob.dx : Rat)≠0 := by
    have := dx_pos
    intro h; have h' : Cert.glob.dx=0 := by exact_mod_cast h
    omega
  generalize (Cert.glob.dx : Rat)=D at hD ⊢
  generalize hxa : (fpX a : Rat)/D=xa
  generalize hxb : (fpX b : Rat)/D=xb
  generalize hxc : (fpX c : Rat)/D=xc
  generalize hya : (fpY a : Rat)/D=ya
  generalize hyb : (fpY b : Rat)/D=yb
  generalize hyc : (fpY c : Rat)/D=yc
  have e1 : (fpX a : Rat)=xa*D := by rw [←hxa,Rat.div_mul_cancel hD]
  have e2 : (fpX b : Rat)=xb*D := by rw [←hxb,Rat.div_mul_cancel hD]
  have e3 : (fpX c : Rat)=xc*D := by rw [←hxc,Rat.div_mul_cancel hD]
  have e4 : (fpY a : Rat)=ya*D := by rw [←hya,Rat.div_mul_cancel hD]
  have e5 : (fpY b : Rat)=yb*D := by rw [←hyb,Rat.div_mul_cancel hD]
  have e6 : (fpY c : Rat)=yc*D := by rw [←hyc,Rat.div_mul_cancel hD]
  rw [e1,e2,e3,e4,e5,e6]
  grind

theorem dx_sq_pos : 0<(Cert.glob.dx : Rat)*(Cert.glob.dx : Rat) := by
  have h : (0 : Rat)<(Cert.glob.dx : Rat) := by
    have := dx_pos
    exact_mod_cast this
  exact Rat.mul_pos h h

theorem pos_of_mul_pos (x D k : Rat) (hD : 0<D) (hk : 0<k) (h : x*D=k) : 0<x := by
  rcases (Rat.le_total : x≤0 ∨ 0≤x) with hx|hx
  · have h1 : 0≤-x := by grind
    have := Rat.mul_nonneg h1 (Rat.le_of_lt hD)
    grind
  · rcases (Rat.le_iff_lt_or_eq.mp hx) with hx|hx
    · exact hx
    · subst hx; grind

theorem fpPt_det_pos (a b c : Nat) (ha : a<901) (hb : b<901) (hc : c<901)
    (h : 0<ldet (fpLook a) (fpLook b) (fpLook c)) :
    0<det2 (sub2 (fpPt b) (fpPt a)) (sub2 (fpPt c) (fpPt a)) :=
  pos_of_mul_pos _ _ _ dx_sq_pos (by exact_mod_cast h) (fpPt_det a b c ha hb hc)

theorem fpPt_det_neg (a b c : Nat) (ha : a<901) (hb : b<901) (hc : c<901)
    (h : ldet (fpLook a) (fpLook b) (fpLook c)<0) :
    0<(-det2 (sub2 (fpPt b) (fpPt a)) (sub2 (fpPt c) (fpPt a))) := by
  apply pos_of_mul_pos _ _ (-((ldet (fpLook a) (fpLook b) (fpLook c) : Int) : Rat)) dx_sq_pos
  · have : ((ldet (fpLook a) (fpLook b) (fpLook c) : Int) : Rat)<0 := by exact_mod_cast h
    grind
  · have := fpPt_det a b c ha hb hc
    grind

/-! ## 4. The rims -/

theorem fpPt_ne (a b : Nat) (ha : a<901) (hb : b<901) (h : fpLook a≠fpLook b) : fpPt a≠fpPt b := by
  intro he
  apply h
  rw [fpLook_eq a (by have := vtab_length_ge; omega),fpLook_eq b (by have := vtab_length_ge; omega)]
  unfold fpPt at he
  simp only [Prod.mk.injEq] at he
  have hD : (Cert.glob.dx : Rat)≠0 := Rat.ne_of_gt (by have := dx_pos; exact_mod_cast this)
  have h1 : (fpX a : Rat)=(fpX b : Rat) := by
    have := congrArg (·*(Cert.glob.dx : Rat)) he.1
    simpa only [Rat.div_mul_cancel hD] using this
  have h2 : (fpY a : Rat)=(fpY b : Rat) := by
    have := congrArg (·*(Cert.glob.dx : Rat)) he.2
    simpa only [Rat.div_mul_cancel hD] using this
  have h1' : fpX a=fpX b := by exact_mod_cast h1
  have h2' : fpY a=fpY b := by exact_mod_cast h2
  rw [h1',h2']

theorem sub2_eq_zero (a b : Q2) (h : sub2 a b=(0,0)) : a=b := by
  obtain ⟨a1,a2⟩ := a; obtain ⟨b1,b2⟩ := b
  simp only [sub2_def,Prod.mk.injEq] at h ⊢
  constructor <;> grind

theorem partRim_is_rim (N : Nat) (part : List Nat) : ∃ j, j<6 ∧ partRim N part=rimEdge j := by
  unfold partRim
  cases h : (List.range 6).find? (fun a => part.contains (lowerRim N a)) with
  | none => exact ⟨0,by omega,rfl⟩
  | some a => exact ⟨a,List.mem_range.mp (List.mem_of_find?_eq_some h),rfl⟩

theorem sourceShift_small (N w : Nat) (hw : w<285) : SectionC.FixedGuardConstruction.sourceShift N w=w := by
  delta SectionC.FixedGuardConstruction.sourceShift; simp [hw]

theorem sourceShift_lt (N w : Nat) (hw : w<901) : SectionC.FixedGuardConstruction.sourceShift N w<901+N := by
  delta SectionC.FixedGuardConstruction.sourceShift; split <;> omega

theorem rim_dot_ne (P : Nat → Q2) (N : Nat) (hP : FootprintAt P N) (part : List Nat) :
    dot2 (sub2 (P (partRim N part).2) (P (partRim N part).1)) (sub2 (P (partRim N part).2) (P (partRim N part).1))≠0 := by
  obtain ⟨j,hj,hr⟩ := partRim_is_rim N part
  have hok : rimOK j=true := List.all_eq_true.mp rims_ok' j (List.mem_range.mpr hj)
  unfold rimOK at hok
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',beq_eq_false_iff_ne] at hok
  obtain ⟨⟨h1,h2⟩,h3⟩ := hok
  rw [hr]
  apply dot2_self_ne_zero
  have pa : P (rimEdge j).1=fpPt (rimEdge j).1 := by
    have := hP (rimEdge j).1 (by omega); rwa [sourceShift_small N _ h1] at this
  have pb : P (rimEdge j).2=fpPt (rimEdge j).2 := by
    have := hP (rimEdge j).2 (by omega); rwa [sourceShift_small N _ h2] at this
  rw [pa,pb]
  intro hz
  exact fpPt_ne _ _ (by omega) (by omega) h3 (sub2_eq_zero _ _ hz).symm

/-! ## 5. M3b -/

theorem extFaces_getD (N q : Nat) (hq : q<1797) :
    (extFaces N).getD q (0,0,0)=SectionC.HistoryPlan.mapLabels (sh N) (extFaces0.getD q (0,0,0)) := by
  unfold extFaces
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_eq_getElem (by rw [lengths_ok.2.2.1]; exact hq)]
  rfl

theorem faceOK_at (q : Nat) (hq : q<1797) : faceOK q (extFaces0.getD q (0,0,0))=true := by
  have hl : q<extFaces0.length := by rw [lengths_ok.2.2.1]; exact hq
  have := facesCheck_spec extFaces0 0 faces_ok q hl
  rw [Nat.zero_add] at this
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]; exact this

/-- The triangle tested by X's `x1Of` for the face `q`. -/
def layoutTri (P : Nat → Q2) (N : Nat) (e : List Bool) (q : Nat) : List Q2 :=
  (triList (lface (layoutOf P N e) q)).map (lP P N (layoutOf P N e))

/-- **M3b: every layout triangle of a decoded state has positive determinant**, given the
footprint points. -/
theorem layout_det_pos (P : Nat → Q2) (N : Nat) (e : List Bool) (hP : FootprintAt P N)
    (hd : decode N e=true) (q : Nat) (hq : q<1797) :
    0<det2 (sub2 ((layoutTri P N e q).getD 1 (0,0)) ((layoutTri P N e q).getD 0 (0,0)))
      (sub2 ((layoutTri P N e q).getD 2 (0,0)) ((layoutTri P N e q).getD 0 (0,0))) := by
  have hok := faceOK_at q hq
  have hfd := extFaces_getD N q hq
  generalize ht : extFaces0.getD q (0,0,0)=t at hok hfd
  obtain ⟨w0,w1,w2⟩ := t
  unfold faceOK at hok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨⟨⟨h0,h1⟩,h2⟩,hs⟩ := hok
  have p0 := hP w0 h0
  have p1 := hP w1 h1
  have p2 := hP w2 h2
  by_cases hup : q<561
  · simp only [hup,ite_true,decide_eq_true_eq] at hs
    have hl := upper_face_layout P N e q (upper_not_in_parts N e q hup)
    unfold layoutTri
    rw [hl,hfd]
    delta SectionC.HistoryPlan.mapLabels
    simp only [triList_def',List.map_cons,List.map_nil]
    have l0 : lP P N (layoutOf P N e) (sh N w0)=fpPt w0 := by
      unfold lP lpt; simp only [sourceShift_lt N w0 h0,↓reduceIte]; exact p0
    have l1 : lP P N (layoutOf P N e) (sh N w1)=fpPt w1 := by
      unfold lP lpt; simp only [sourceShift_lt N w1 h1,↓reduceIte]; exact p1
    have l2 : lP P N (layoutOf P N e) (sh N w2)=fpPt w2 := by
      unfold lP lpt; simp only [sourceShift_lt N w2 h2,↓reduceIte]; exact p2
    rw [l0,l1,l2]
    exact fpPt_det_pos w0 w1 w2 h0 h1 h2 hs
  · simp only [hup,ite_false,decide_eq_true_eq] at hs
    have hlow : q∈lowerList := by
      unfold lowerList
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hq,by unfold lowerV; simp; omega⟩
    obtain ⟨part,hpart,hqp⟩ := lowerParts_cover N e hd q hlow
    have hl := lower_face_layout P N e part hpart q hqp
    unfold layoutTri
    have e1 : (triList (lface (layoutOf P N e) q)).map (lP P N (layoutOf P N e))=
        (triList (lface (layoutOf P N e) q)).map (lpt P N (layoutOf P N e)) := rfl
    rw [e1,hl,hfd]
    delta SectionC.HistoryPlan.mapLabels
    simp only [triList_def',List.map_cons,List.map_nil,List.getD_cons_zero,List.getD_cons_succ]
    rw [p0,p1,p2,reflect_det _ _ _ _ _ (rim_dot_ne P N hP part)]
    exact fpPt_det_neg w0 w1 w2 h0 h1 h2 hs

/-- **M3b for the preliminary reference**, under the footprint hypothesis. -/
theorem preliminary_layout_det_pos (x : W) (hfp : FootprintVtab x) (o : SectionD.BinarySourceAssembly.Output)
    (ho : Con.preliminary x=some o) (e : List Bool) (hd : decode (srcN x) e=true) (q : Nat) (hq : q<1797) :
    0<det2 (sub2 ((layoutTri (refP o) (srcN x) e q).getD 1 (0,0)) ((layoutTri (refP o) (srcN x) e q).getD 0 (0,0)))
      (sub2 ((layoutTri (refP o) (srcN x) e q).getD 2 (0,0)) ((layoutTri (refP o) (srcN x) e q).getD 0 (0,0))) :=
  layout_det_pos (refP o) (srcN x) e (hfp o ho) hd q hq

end ConvexUnfolding.SectionI.Ext
