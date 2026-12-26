module

public import ConvexUnfolding.Nets.Body.Stable

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Closed form of the reference points at the fixed labels (prose Lemma 3) and `FootprintPoints`

Module `ConvexUnfolding.Nets.Body.Closed`, namespace `ConvexUnfolding.SectionI.Con.RefSem`.

With `N = srcN x`, `T = srcT x`, `(t0,t1,t2,ε) = Con.boxPoint N T` and the certified
vertex table `Cert.vtab` (input-independent literal records, scalings `Cert.glob.dx`, `Cert.glob.dh`):

* **`refPoint_box`** (W3's G2a, the design notes §2, verbatim quantifiers): for every valid
  word, every `L`, every `0 ≤ xi ≤ 1` and every fixed label `j < 901`, there are a record `r` and a
  profile value `d` with `Cert.vtab[j]? = some r`, `DOk Cert.glob r d` and
  `Con.refPoint o (sourceShift N j) = ⟨(r.pt glob (1/T) t0 t1 t2 ε d).x, ….y, ….z⟩`, i.e. footprint
  `(X_j, Y_j)/dx` and height `(h0_j + g_j/T + Σ t_i b_ij)/dh + (2^-768/T)·ε·d`, `0 ≤ d·dD ≤ dm_j`;
* **`refPoint_prelim_closed`**: for the preliminary reference (`xi = 0`) the profile vanishes:
  `Con.refPoint o (sourceShift N j) = r.pt glob (1/T) t0 t1 t2 ε 0` (exact closed form);
* `footTable j = (X_j/dx, Y_j/dx)` (literal table), `unshift`;
* **`footprintPoints : FootprintPoints`**: `Ext.refP o v = footTable (unshift N v)` at every non-source
  label `v` of the preliminary reference (input-independent; no dependence on `L`, `xi`, weights);
  `footprint_reference`: the same for `Con.reference H x` (via `pointsStable`).

Route: `refPoint_corner` (ConvexUnfolding.Nets.Body.RefPoint) + `height_decomposition`, `formRun_rel`,
`corner_point` (kernel facts `macro_ok`, `births_ok` already checked in `ConvexUnfolding.Nets.FixedSupport.CertTable`).
No new kernel table. -/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con.RefSem

open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionI.FixedSupportCompletion
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.FixedGuardData
open ConvexUnfolding.SectionC.CyclicHistory
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)

/-- Shared core: a reference point at a fixed label is the evaluation of a corner of the
symbolic replay `formRun xi` related to the table record of its label. -/
theorem refPoint_form (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (L : Nat) (xi : Rat) (hxi0 : 0≤xi) (hxi1 : xi≤1) (o : Output)
    (h : Interface.referenceOf relief x L xi=some o) (j : Nat) (hj : j<901) :
    ∃ (r : VRec) (p : RPt HForm) (outx : List (RFacet HForm)) (g : RFacet HForm),
      vtab[j]?=some r ∧ CornerRel glob p r ∧ formRun xi=some outx ∧ g∈outx ∧
      (p=g.p0 ∨ p=g.p1 ∨ p=g.p2) ∧
      refPoint o (sourceShift (srcN x) j)=toQ3 (p.map (HForm.eval (1/(srcT x:Rat))
        (boxPoint (srcN x) (srcT x)).1 (boxPoint (srcN x) (srcT x)).2.1
        (boxPoint (srcN x) (srcT x)).2.2.1 (boxPoint (srcN x) (srcT x)).2.2.2)) := by
  obtain ⟨out,hrun,hh,hcor⟩ := refPoint_corner x src hx L xi o h
  have hh' := hh
  rw [relief_box (srcN x) (srcT x) xi] at hh'
  obtain ⟨outx,_,hfx,_,heq,_,_⟩ := height_decomposition o.environment hrun _ _ _ _ _ xi hxi0 hxi1 out hh'
  obtain ⟨out2,hf2,hrel⟩ := formRun_rel glob vtab macro_ok births_ok xi hxi0 hxi1
  have e2 : outx=out2 := Option.some.inj (hfx.symm.trans hf2)
  subst e2
  obtain ⟨i,t,ht,hct⟩ := labels14_cover j hj
  have hlen : out.length=labels14.length := by
    rw [actual_length o.environment hrun _ out hh,final_face_count]
  have hi : i<out.length := by
    rw [hlen]; obtain ⟨h1,_⟩ := List.getElem?_eq_some_iff.mp ht; exact h1
  have hf : out[i]?=some out[i] := List.getElem?_eq_getElem hi
  have hi' : (out.map refFacet)[i]?=some (refFacet out[i]) := by rw [List.getElem?_map,hf]; rfl
  rw [heq,List.getElem?_map] at hi'
  obtain ⟨g,hg,hgf⟩ := Option.map_eq_some_iff.mp hi'
  obtain ⟨va,vb,vc,ha,hb,hc,ra,rb,rc⟩ := rel2_getElem _ _ _ i g t hrel hg ht
  have hgm : g∈outx := List.mem_of_getElem? hg
  rcases hct with hc1|hc1|hc1
  · refine ⟨va,g.p0,outx,g,hc1 ▸ ha,ra,hfx,hgm,Or.inl rfl,?_⟩
    rw [hcor i out[i] t j _ hf ht (Or.inl ⟨hc1,rfl⟩),← hgf]
    rfl
  · refine ⟨vb,g.p1,outx,g,hc1 ▸ hb,rb,hfx,hgm,Or.inr (Or.inl rfl),?_⟩
    rw [hcor i out[i] t j _ hf ht (Or.inr (Or.inl ⟨hc1,rfl⟩)),← hgf]
    rfl
  · refine ⟨vc,g.p2,outx,g,hc1 ▸ hc,rc,hfx,hgm,Or.inr (Or.inr rfl),?_⟩
    rw [hcor i out[i] t j _ hf ht (Or.inr (Or.inr ⟨hc1,rfl⟩)),← hgf]
    rfl

/-- **Lemma 3 in Lean (W3's G2a).** Closed form of every reference point at a fixed label, for every
`L` and every `0 ≤ xi ≤ 1`: an input-independent table record, the box point of the input, and a
profile value `d` with `0 ≤ d·dD ≤ dm_j`. -/
theorem refPoint_box (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (L : Nat) (xi : Rat) (hxi0 : 0≤xi) (hxi1 : xi≤1) (o : Output)
    (h : Interface.referenceOf relief x L xi=some o) (j : Nat) (hj : j<901) :
    ∃ (r : VRec) (d : Rat), vtab[j]?=some r ∧ DOk glob r d ∧
      refPoint o (sourceShift (srcN x) j)=
        ⟨(r.pt glob (1/(srcT x:Rat)) (boxPoint (srcN x) (srcT x)).1 (boxPoint (srcN x) (srcT x)).2.1
            (boxPoint (srcN x) (srcT x)).2.2.1 (boxPoint (srcN x) (srcT x)).2.2.2 d).x,
          (r.pt glob (1/(srcT x:Rat)) (boxPoint (srcN x) (srcT x)).1 (boxPoint (srcN x) (srcT x)).2.1
            (boxPoint (srcN x) (srcT x)).2.2.1 (boxPoint (srcN x) (srcT x)).2.2.2 d).y,
          (r.pt glob (1/(srcT x:Rat)) (boxPoint (srcN x) (srcT x)).1 (boxPoint (srcN x) (srcT x)).2.1
            (boxPoint (srcN x) (srcT x)).2.2.1 (boxPoint (srcN x) (srcT x)).2.2.2 d).z⟩ := by
  obtain ⟨r,p,_,_,hr,hrel,_,_,_,hp⟩ := refPoint_form x src hx L xi hxi0 hxi1 o h j hj
  obtain ⟨hpt,hd⟩ := corner_point glob glob_dx glob_dh p r hrel (1/(srcT x:Rat))
    (boxPoint (srcN x) (srcT x)).1 (boxPoint (srcN x) (srcT x)).2.1
    (boxPoint (srcN x) (srcT x)).2.2.1 (boxPoint (srcN x) (srcT x)).2.2.2
  refine ⟨r,p.z.d,hr,hd,?_⟩
  rw [hp,hpt]
  rfl

theorem reliefParameter_unit (H : Nat) : 0≤ReliefSelection.reliefParameter H ∧ ReliefSelection.reliefParameter H≤1 :=
  ⟨radius_nonneg _,radius_le_one _⟩

/-- `refPoint_box` for the final reference `Con.reference H x`. -/
theorem refPoint_box_reference (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : Output) (h : reference H x=some o) (j : Nat) (hj : j<901) :
    ∃ (r : VRec) (d : Rat), vtab[j]?=some r ∧ DOk glob r d ∧
      refPoint o (sourceShift (srcN x) j)=toQ3 (r.pt glob (1/(srcT x:Rat)) (boxPoint (srcN x) (srcT x)).1
        (boxPoint (srcN x) (srcT x)).2.1 (boxPoint (srcN x) (srcT x)).2.2.1 (boxPoint (srcN x) (srcT x)).2.2.2 d) :=
  refPoint_box x src hx _ _ (reliefParameter_unit (H x)).1 (reliefParameter_unit (H x)).2 o h j hj

/-- At `xi = 0` every corner of the symbolic replay has profile `d = 0`. -/
theorem formRun_zero_d (outx : List (RFacet HForm)) (h : formRun 0=some outx) :
    ∀ g, g∈outx → g.All (fun z => z.d=0) := by
  apply rhist_forall formAp (fun z => z.d=0) _ macroForm (planItems (unitForm 0)) outx _ _ h
  · intro c0 c1 c2 z0 z1 z2 r _ _ _ h0 h1 h2 hr
    show c0*z0.d+c1*z1.d+c2*z2.d+r.d=0
    rw [h0,h1,h2,hr]
    simp only [Rat.mul_zero,Rat.add_zero]
  · intro f hf
    unfold macroForm at hf
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hf
    exact ⟨rfl,rfl,rfl⟩
  · intro it hit
    obtain ⟨p0,p1,p2,k,hk⟩ := planItemsFrom_positive (unitForm 0) 0 plan it hit
    refine ⟨p0,p1,p2,?_⟩
    rw [hk]
    show pertUnit 0 k=0
    unfold pertUnit
    split
    · split
      · rw [Rat.pow_succ,Rat.mul_zero]
      · rfl
    · rfl

/-- **Exact closed form of the preliminary reference points** (`xi = 0`): footprint `(X_j, Y_j)/dx`
and height `(h0_j + g_j/T + Σ t_i b_ij)/dh`, all records input-independent. -/
theorem refPoint_prelim_closed (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : Output) (h : preliminary x=some o) (j : Nat) (hj : j<901) :
    ∃ r : VRec, vtab[j]?=some r ∧
      refPoint o (sourceShift (srcN x) j)=toQ3 (r.pt glob (1/(srcT x:Rat)) (boxPoint (srcN x) (srcT x)).1
        (boxPoint (srcN x) (srcT x)).2.1 (boxPoint (srcN x) (srcT x)).2.2.1 (boxPoint (srcN x) (srcT x)).2.2.2 0) := by
  obtain ⟨r,p,outx,g,hr,hrel,hfx,hgm,hpg,hp⟩ :=
    refPoint_form x src hx 0 0 (Rat.le_refl) (by decide) o h j hj
  have hd : p.z.d=0 := by
    have hall := formRun_zero_d outx hfx g hgm
    rcases hpg with rfl|rfl|rfl
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2
  obtain ⟨hpt,_⟩ := corner_point glob glob_dx glob_dh p r hrel (1/(srcT x:Rat))
    (boxPoint (srcN x) (srcT x)).1 (boxPoint (srcN x) (srcT x)).2.1
    (boxPoint (srcN x) (srcT x)).2.2.1 (boxPoint (srcN x) (srcT x)).2.2.2
  refine ⟨r,hr,?_⟩
  rw [hp,hpt,hd]

/-! ## `FootprintPoints` -/

/-- The input-independent footprint table: `(X_j/dx, Y_j/dx)` from the records. -/
def footTable (j : Nat) : Rat × Rat :=
  match vtab[j]? with
  | some r => ((r.x.val:Rat)*(1/(glob.dx:Rat)),(r.y.val:Rat)*(1/(glob.dx:Rat)))
  | none => (0,0)

/-- Inverse of `sourceShift N` on non-source labels. -/
def unshift (N v : Nat) : Nat := if v<285 then v else v-N

theorem unshift_shift (N j : Nat) : unshift N (sourceShift N j)=j := by
  unfold unshift sourceShift
  by_cases h : j<285
  · simp [h]
  · have h2 : ¬j+N<285 := by omega
    simp only [h,h2,↓reduceIte]
    omega

theorem vtab_length : vtab.length=901 := by decide +kernel

/-- **FootprintPoints** (HGT M3b): at every non-source label the preliminary reference footprint
is the literal table entry of the unshifted label. -/
def FootprintPoints : Prop :=
  ∀ x src, BinarySource.parse x=some src → ∀ o, preliminary x=some o →
    ∀ v, Ext.NotSrc (srcN x) v → Ext.refP o v=footTable (unshift (srcN x) v)

theorem footprintPoints : FootprintPoints := by
  intro x src hx o ho v hv
  have hv' : v<285 ∨ 285+srcN x≤v := hv
  unfold Ext.refP
  by_cases hlt : v<901+srcN x
  · obtain ⟨j,hj,rfl⟩ := notSrc_shift (srcN x) v hv' hlt
    obtain ⟨r,hr,hp⟩ := refPoint_prelim_closed x src hx o ho j hj
    rw [hp,unshift_shift]
    unfold footTable
    rw [hr]
    rfl
  · have hz := refPoint_outside x src hx 0 0 o ho v (by omega)
    rw [hz]
    have hu : unshift (srcN x) v=v-srcN x := by
      unfold unshift; simp only [show ¬v<285 by omega,↓reduceIte]
    unfold footTable
    rw [hu,List.getElem?_eq_none (by rw [vtab_length]; omega)]

/-- `FootprintPoints` for the final reference `Con.reference H x`. -/
theorem footprint_reference (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o' : Output) (h : reference H x=some o') :
    ∀ v, Ext.NotSrc (srcN x) v → Ext.refP o' v=footTable (unshift (srcN x) v) := by
  obtain ⟨o,ho,_⟩ := preliminary_isSome x src hx
  intro v hv
  rw [pointsStable H x o o' ho h v hv]
  exact footprintPoints x src hx o ho v hv

end ConvexUnfolding.SectionI.Con.RefSem
