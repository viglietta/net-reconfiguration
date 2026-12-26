module

public import ConvexUnfolding.Nets.Validation.SignedSide
public import ConvexUnfolding.Nets.Body.FixedBridge

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# (G), generic part: reference values, source-fan corners, rotations, rows from cells

Module `ConvexUnfolding.Nets.Validation.RefBridge`.

**What is proved** (all unconditional, generic lemmas used by `ConvexUnfolding.Nets.Validation.RefRows`):
* `totalJet_value_zero`: `(totalJet e).value = PointwiseEvaluation.value 0 e` for **every**
  expression (no safety hypothesis: both sides use total arithmetic). Hence `refPoint_value`:
  `Con.refPoint o v = (Con.vertexE3 o v).value 0`, linking CON's reference points to F's `f.value 0`.
* `yorder_lt`, `yorder_getD_inj`: the source samples of a `YOrder` list have strictly decreasing
  `y`, all below the previous sample.
* `srcPt`, `fan_corners`: the corners at `u = 0` of the source fan
  (`faces a bs`, labels `SourceRows.labels p q n`) are given label-wise by `srcPt`
  (`0 ↦ origin`, `1 ↦ port`, `p ↦ samplePoint a`, `q+k ↦ samplePoint bs[k]`);
  `srcLabels_range`: those labels lie in `{0,1,p} ∪ [q, q+n)`.
* `rot_support`, `ecorner_of_rot`: a rotated fixed facet has the same support functional and the
  same corner set; its label/corner pairs are F's `ECornerAt` pairs of the unrotated facet.
* `fixed_cell_support`: a rotated non-parent fixed facet (F's `FixedSupports` and the strict cross
  support) supports every fixed point and every source sample, with equality exactly at its corners.
* `row_of_cell`: from a facet whose corners are the points of the labels `t`, with nonzero edge
  cross product and vertex support over all labels `< n`, the row demanded by
  `theoremV_of_signedSide` at the sorted triple `sortLabel t`.
* `cross_ne_of_area`: positive `physicalArea` value at `u = 0` gives a nonzero edge cross product.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Val

open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionC ConvexUnfolding.SectionD
open ConvexUnfolding.SectionC.SourceReferenceGradients (Sample samplePoint YOrder)
open ConvexUnfolding.SectionC.SourceCurvatureCycle (origin port)
open ConvexUnfolding.SectionD.SourceFanReferenceSupport (signedSide VertexSupport Face faces)
open ConvexUnfolding.SectionI.FixedSupportCompletion (FixedSupports fixedPoints IsCorner corners_mem ECornerAt)

/-! ## Reference values -/

/-- Jet value = pointwise value at `0`, for every expression. -/
theorem totalJet_value_zero (e : DividedDifference.Expr) :
    (ExprSafety.totalJet e).value=PointwiseEvaluation.value 0 e := by
  induction e with
  | const q => rfl
  | param => rfl
  | neg e ih =>
    show -(ExprSafety.totalJet e).value= -(PointwiseEvaluation.value 0 e)
    rw [ih]
  | add e f ihe ihf =>
    show (ExprSafety.totalJet e).value+(ExprSafety.totalJet f).value=
      PointwiseEvaluation.value 0 e+PointwiseEvaluation.value 0 f
    rw [ihe,ihf]
  | mul e f ihe ihf =>
    show (ExprSafety.totalJet e).value*(ExprSafety.totalJet f).value=
      PointwiseEvaluation.value 0 e*PointwiseEvaluation.value 0 f
    rw [ihe,ihf]
  | inv e ih =>
    show 1/(ExprSafety.totalJet e).value=1/PointwiseEvaluation.value 0 e
    rw [ih]

/-- CON's reference point is F's value at `u = 0` of the vertex expression. -/
theorem refPoint_value (o : SectionD.BinarySourceAssembly.Output) (v : Nat) :
    Con.refPoint o v=(Con.vertexE3 o v).value 0 := by
  show (⟨(ExprSafety.totalJet (Con.vertexE3 o v).x).value,(ExprSafety.totalJet (Con.vertexE3 o v).y).value,
    (ExprSafety.totalJet (Con.vertexE3 o v).z).value⟩ : Q3)=
    ⟨PointwiseEvaluation.value 0 (Con.vertexE3 o v).x,PointwiseEvaluation.value 0 (Con.vertexE3 o v).y,
      PointwiseEvaluation.value 0 (Con.vertexE3 o v).z⟩
  rw [totalJet_value_zero,totalJet_value_zero,totalJet_value_zero]

/-! ## Source samples -/

theorem yorder_lt (a : Sample) (ps : List Sample) (h : YOrder a ps) : ∀ p, p∈ps → p.1<a.1 := by
  induction ps generalizing a with
  | nil => intro p hp; cases hp
  | cons b bs ih =>
    intro p hp
    have h1 : b.1<a.1 := h.1
    rcases List.mem_cons.mp hp with rfl|hp
    · exact h1
    · have := ih b h.2 p hp; grind

theorem yorder_getD_inj (a : Sample) (ps : List Sample) (h : YOrder a ps) :
    ∀ i j, i<ps.length → j<ps.length → (ps.getD i (0,0)).1=(ps.getD j (0,0)).1 → i=j := by
  induction ps generalizing a with
  | nil => intro i j hi; cases hi
  | cons b bs ih =>
    have hlt := yorder_lt b bs h.2
    intro i j hi hj he
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        exfalso
        have hj' : j<bs.length := by simp only [List.length_cons] at hj; omega
        simp only [List.getD_cons_zero,List.getD_cons_succ] at he
        have hm : bs.getD j (0,0)∈bs := by
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj',Option.getD_some]; exact List.getElem_mem hj'
        have := hlt _ hm
        rw [←he] at this
        exact Rat.lt_irrefl this
    | succ i =>
      cases j with
      | zero =>
        exfalso
        have hi' : i<bs.length := by simp only [List.length_cons] at hi; omega
        simp only [List.getD_cons_zero,List.getD_cons_succ] at he
        have hm : bs.getD i (0,0)∈bs := by
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi',Option.getD_some]; exact List.getElem_mem hi'
        have := hlt _ hm
        rw [he] at this
        exact Rat.lt_irrefl this
      | succ j =>
        simp only [List.getD_cons_succ] at he
        have := ih b h.2 i j (by simp only [List.length_cons] at hi; omega)
          (by simp only [List.length_cons] at hj; omega) he
        omega

/-- Label-wise reference corners of the source fan. -/
def srcPt (a : Sample) (bs : List Sample) (p q v : Nat) : Q3 :=
  if v=0 then origin else if v=1 then port else if v=p then samplePoint a
  else samplePoint (bs.getD (v-q) (0,0))

theorem srcLabels_range : ∀ (n p q : Nat) (t : HistoryPlan.Labels), t∈SourceRows.labels p q n →
    ∀ v, (v=t.1 ∨ v=t.2.1 ∨ v=t.2.2) → v=0 ∨ v=1 ∨ v=p ∨ (q≤v ∧ v<q+n)
  | 0, p, q, t, ht, v, hv => by
    have ht' : t=(0,1,p) := List.mem_singleton.mp ht
    subst ht'
    rcases hv with rfl|rfl|rfl <;> simp
  | n+1, p, q, t, ht, v, hv => by
    change t∈(p,0,q)::(1,p,q)::SourceRows.labels q (q+1) n at ht
    rcases List.mem_cons.mp ht with rfl|ht
    · rcases hv with rfl|rfl|rfl <;> (try dsimp only) <;> omega
    rcases List.mem_cons.mp ht with rfl|ht
    · rcases hv with rfl|rfl|rfl <;> (try dsimp only) <;> omega
    have := srcLabels_range n q (q+1) t ht v hv
    omega

theorem srcPt_step (a b : Sample) (bs : List Sample) (p q v : Nat) (hp : 2≤p) (hpq : p<q)
    (hv : v=0 ∨ v=1 ∨ v=q ∨ q+1≤v) : srcPt b bs q (q+1) v=srcPt a (b::bs) p q v := by
  unfold srcPt
  by_cases h0 : v=0
  · simp [h0]
  by_cases h1 : v=1
  · simp [h1]
  by_cases hq : v=q
  · subst hq
    have : v≠p := by omega
    simp [h0,h1,this]
  · have hp' : v≠p := by omega
    have hv' : q+1≤v := by omega
    have e : v-q=(v-(q+1))+1 := by omega
    simp only [h0,h1,hq,hp',↓reduceIte,e,List.getD_cons_succ]

/-- **Corners of the source fan at `u = 0`, label by label.** -/
theorem fan_corners (bs : List Sample) : ∀ (a : Sample) (p q : Nat), 2≤p → p<q →
    ∀ t G, (t,G)∈(SourceRows.labels p q bs.length).zip ((faces a bs).map Face.facet) →
      G.p0=srcPt a bs p q t.1 ∧ G.p1=srcPt a bs p q t.2.1 ∧ G.p2=srcPt a bs p q t.2.2 := by
  induction bs with
  | nil =>
    intro a p q hp hpq t G h
    change (t,G)∈[((0,1,p),(Face.base a).facet)] at h
    have e := List.mem_singleton.mp h
    cases e
    have h1 : p≠0 := by omega
    have h2 : p≠1 := by omega
    refine ⟨?_,?_,?_⟩ <;> simp [srcPt,Face.facet,h1,h2]
  | cons b bs ih =>
    intro a p q hp hpq t G h
    change (t,G)∈((p,0,q),(Face.left a b).facet)::((1,p,q),(Face.right a b).facet)::
      (SourceRows.labels q (q+1) bs.length).zip ((faces b bs).map Face.facet) at h
    have hp0 : p≠0 := by omega
    have hp1 : p≠1 := by omega
    have hq0 : q≠0 := by omega
    have hq1 : q≠1 := by omega
    have hqp : q≠p := by omega
    rcases List.mem_cons.mp h with e|h
    · cases e
      refine ⟨?_,?_,?_⟩ <;> simp [srcPt,Face.facet,hp0,hp1,hq0,hq1,hqp]
    rcases List.mem_cons.mp h with e|h
    · cases e
      refine ⟨?_,?_,?_⟩ <;> simp [srcPt,Face.facet,hp0,hp1,hq0,hq1,hqp]
    obtain ⟨g0,g1,g2⟩ := ih b q (q+1) (by omega) (by omega) t G h
    have ht := List.of_mem_zip h
    have hr := fun v hv => srcLabels_range bs.length q (q+1) t ht.1 v hv
    have st : ∀ v, (v=t.1 ∨ v=t.2.1 ∨ v=t.2.2) → srcPt b bs q (q+1) v=srcPt a (b::bs) p q v := by
      intro v hv
      apply srcPt_step a b bs p q v hp hpq
      have := hr v hv
      omega
    refine ⟨?_,?_,?_⟩
    · rw [g0]; exact st _ (Or.inl rfl)
    · rw [g1]; exact st _ (Or.inr (Or.inl rfl))
    · rw [g2]; exact st _ (Or.inr (Or.inr rfl))

/-! ## Support functionals -/

theorem signedSide_base (G : PointwiseStellarAlgebra.Facet) (a b c p : Q3) (ha : signedSide G a=0) :
    signedSide ⟨a,b,c,G.normal⟩ p=signedSide G p := by
  have e : signedSide ⟨a,b,c,G.normal⟩ p=signedSide G p-signedSide G a := by
    unfold signedSide dot3 sub3; grind
  rw [e,ha]; grind

/-- Rotation keeps the support functional and the corner set (given zero side at the corners). -/
theorem rot_support (t : CyclicHistory.Turn) (f : LiteralStellarBirth.EFacet)
    (hz : signedSide (f.value 0) (f.value 0).p0=0 ∧ signedSide (f.value 0) (f.value 0).p1=0 ∧
      signedSide (f.value 0) (f.value 0).p2=0) (p : Q3) :
    signedSide ((CyclicHistory.rotate t f).value 0) p=signedSide (f.value 0) p ∧
    ((p=((CyclicHistory.rotate t f).value 0).p0 ∨ p=((CyclicHistory.rotate t f).value 0).p1 ∨
        p=((CyclicHistory.rotate t f).value 0).p2) ↔
      (p=(f.value 0).p0 ∨ p=(f.value 0).p1 ∨ p=(f.value 0).p2)) := by
  cases t with
  | stay => exact ⟨rfl,Iff.rfl⟩
  | once =>
    refine ⟨signedSide_base (f.value 0) _ _ _ p hz.2.1,?_⟩
    show (p=(f.value 0).p1 ∨ p=(f.value 0).p2 ∨ p=(f.value 0).p0) ↔ _
    grind
  | twice =>
    refine ⟨signedSide_base (f.value 0) _ _ _ p hz.2.2,?_⟩
    show (p=(f.value 0).p2 ∨ p=(f.value 0).p0 ∨ p=(f.value 0).p1) ↔ _
    grind

/-- Label/corner pairs of a rotated cell are `ECornerAt` pairs of the unrotated facet. -/
theorem ecorner_of_rot (t : CyclicHistory.Turn) (u : HistoryPlan.Labels) (f : LiteralStellarBirth.EFacet)
    (P : Nat → Q3) (sh : Nat → Nat)
    (h0 : P (sh (HistoryPlan.rotateLabels t u).1)=((CyclicHistory.rotate t f).value 0).p0)
    (h1 : P (sh (HistoryPlan.rotateLabels t u).2.1)=((CyclicHistory.rotate t f).value 0).p1)
    (h2 : P (sh (HistoryPlan.rotateLabels t u).2.2)=((CyclicHistory.rotate t f).value 0).p2)
    (v : Nat) (hv : v=sh (HistoryPlan.rotateLabels t u).1 ∨ v=sh (HistoryPlan.rotateLabels t u).2.1 ∨
      v=sh (HistoryPlan.rotateLabels t u).2.2) :
    ∃ j, v=sh j ∧ ECornerAt f u j (P v) := by
  cases t with
  | stay =>
    change P (sh u.1)=(f.value 0).p0 at h0
    change P (sh u.2.1)=(f.value 0).p1 at h1
    change P (sh u.2.2)=(f.value 0).p2 at h2
    change v=sh u.1 ∨ v=sh u.2.1 ∨ v=sh u.2.2 at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨u.1,rfl,Or.inl ⟨rfl,h0.symm⟩⟩
    · exact ⟨u.2.1,rfl,Or.inr (Or.inl ⟨rfl,h1.symm⟩)⟩
    · exact ⟨u.2.2,rfl,Or.inr (Or.inr ⟨rfl,h2.symm⟩)⟩
  | once =>
    change P (sh u.2.1)=(f.value 0).p1 at h0
    change P (sh u.2.2)=(f.value 0).p2 at h1
    change P (sh u.1)=(f.value 0).p0 at h2
    change v=sh u.2.1 ∨ v=sh u.2.2 ∨ v=sh u.1 at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨u.2.1,rfl,Or.inr (Or.inl ⟨rfl,h0.symm⟩)⟩
    · exact ⟨u.2.2,rfl,Or.inr (Or.inr ⟨rfl,h1.symm⟩)⟩
    · exact ⟨u.1,rfl,Or.inl ⟨rfl,h2.symm⟩⟩
  | twice =>
    change P (sh u.2.2)=(f.value 0).p2 at h0
    change P (sh u.1)=(f.value 0).p0 at h1
    change P (sh u.2.1)=(f.value 0).p1 at h2
    change v=sh u.2.2 ∨ v=sh u.1 ∨ v=sh u.2.1 at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨u.2.2,rfl,Or.inr (Or.inr ⟨rfl,h0.symm⟩)⟩
    · exact ⟨u.1,rfl,Or.inl ⟨rfl,h1.symm⟩⟩
    · exact ⟨u.2.1,rfl,Or.inr (Or.inl ⟨rfl,h2.symm⟩)⟩

/-- Zero side of a fixed facet at its own corners (from `FixedSupports`). -/
theorem fixed_own_zero (out : List LiteralStellarBirth.EFacet) (hsup : FixedSupports out) (k : Nat)
    (f : LiteralStellarBirth.EFacet) (hf : out[k]?=some f) :
    signedSide (f.value 0) (f.value 0).p0=0 ∧ signedSide (f.value 0) (f.value 0).p1=0 ∧
      signedSide (f.value 0) (f.value 0).p2=0 := by
  obtain ⟨_,_,_,_,_,hs,_⟩ := hsup
  have hk := (hs k f hf).1
  obtain ⟨m0,m1,m2⟩ := corners_mem out k f hf
  exact ⟨((hk _ m0).2).mpr (Or.inl rfl),((hk _ m1).2).mpr (Or.inr (Or.inl rfl)),
    ((hk _ m2).2).mpr (Or.inr (Or.inr rfl))⟩

/-- **Support of a rotated non-parent fixed facet** over the fixed points and the source samples. -/
theorem fixed_cell_support (out : List LiteralStellarBirth.EFacet) (hsup : FixedSupports out) (Ws : List Q3)
    (hcross : ∀ (i : Nat) (f : LiteralStellarBirth.EFacet), out[i]?=some f → 1≤i →
      ∀ p, p∈Ws → signedSide (f.value 0) p<0)
    (k : Nat) (hk : 1≤k) (f : LiteralStellarBirth.EFacet) (hf : out[k]?=some f) (t : CyclicHistory.Turn)
    (p : Q3) (hp : p∈fixedPoints out ∨ p∈Ws) :
    signedSide ((CyclicHistory.rotate t f).value 0) p≤0 ∧
      (signedSide ((CyclicHistory.rotate t f).value 0) p=0 ↔
        p=((CyclicHistory.rotate t f).value 0).p0 ∨ p=((CyclicHistory.rotate t f).value 0).p1 ∨
          p=((CyclicHistory.rotate t f).value 0).p2) := by
  have hz := fixed_own_zero out hsup k f hf
  obtain ⟨e,ec⟩ := rot_support t f hz p
  rw [e,ec]
  have hsupk := hsup.2.2.2.2.2.1 k f hf
  rcases hp with hp|hp
  · exact hsupk.1 p hp
  · have hneg := hcross k f hf hk p hp
    refine ⟨Rat.le_of_lt hneg,?_⟩
    constructor
    · intro h0; rw [h0] at hneg; exact absurd hneg (by decide)
    · intro hc
      obtain ⟨m0,m1,m2⟩ := corners_mem out k f hf
      have hfp : p∈fixedPoints out := by
        rcases hc with rfl|rfl|rfl
        · exact m0
        · exact m1
        · exact m2
      have := ((hsupk.1 p hfp).2).mpr hc
      rw [this] at hneg; exact absurd hneg (by decide)

/-! ## Rows from cells -/

theorem corner_perm (P : Nat → Q3) (a b c : Nat) (p : Q3) :
    (p=P (Con.sortLabel (a,b,c)).a ∨ p=P (Con.sortLabel (a,b,c)).b ∨ p=P (Con.sortLabel (a,b,c)).c) ↔
      (p=P a ∨ p=P b ∨ p=P c) := by
  rcases sortLabel_cases a b c with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ |
      ⟨h1,h2,h3⟩ <;> rw [h1,h2,h3] <;> grind

/-- **A row of `theoremV_of_signedSide` from one cell.** -/
theorem row_of_cell (n : Nat) (P : Nat → Q3) (a b c : Nat) (G : PointwiseStellarAlgebra.Facet)
    (h0 : G.p0=P a) (h1 : G.p1=P b) (h2 : G.p2=P c) (ha : a<n) (hb : b<n) (hc : c<n)
    (hnc : sq3 (cross3 (sub3 G.p1 G.p0) (sub3 G.p2 G.p0))≠0)
    (hsup : ∀ v, v<n → signedSide G (P v)≤0 ∧
      (signedSide G (P v)=0 ↔ P v=G.p0 ∨ P v=G.p1 ∨ P v=G.p2)) :
    ∃ F : PointwiseStellarAlgebra.Facet,
      F.p0=P (Con.sortLabel (a,b,c)).a ∧ F.p1=P (Con.sortLabel (a,b,c)).b ∧
      F.p2=P (Con.sortLabel (a,b,c)).c ∧
      sq3 (cross3 (sub3 (P (Con.sortLabel (a,b,c)).b) (P (Con.sortLabel (a,b,c)).a))
        (sub3 (P (Con.sortLabel (a,b,c)).c) (P (Con.sortLabel (a,b,c)).a)))≠0 ∧
      ∀ v, v<n → signedSide F (P v)≤0 ∧
        (signedSide F (P v)=0 ↔ P v=F.p0 ∨ P v=F.p1 ∨ P v=F.p2) := by
  refine ⟨⟨P (Con.sortLabel (a,b,c)).a,P (Con.sortLabel (a,b,c)).b,P (Con.sortLabel (a,b,c)).c,G.normal⟩,
    rfl,rfl,rfl,?_,?_⟩
  · have ht := tri_sortLabel P a b c
    unfold tri at ht
    rw [ht,←h0,←h1,←h2]
    exact hnc
  · have hz : ∀ v, v<n → (v=a ∨ v=b ∨ v=c) → signedSide G (P v)=0 := by
      intro v hv hv'
      apply ((hsup v hv).2).mpr
      rcases hv' with rfl|rfl|rfl
      · exact Or.inl h0.symm
      · exact Or.inr (Or.inl h1.symm)
      · exact Or.inr (Or.inr h2.symm)
    have hm := (sortLabel_mem a b c).1
    have hza : signedSide G (P (Con.sortLabel (a,b,c)).a)=0 := by
      rcases hm with e|e|e <;> rw [e]
      · exact hz a ha (Or.inl rfl)
      · exact hz b hb (Or.inr (Or.inl rfl))
      · exact hz c hc (Or.inr (Or.inr rfl))
    intro v hv
    rw [signedSide_base G _ _ _ (P v) hza]
    refine ⟨(hsup v hv).1,?_⟩
    rw [(hsup v hv).2,h0,h1,h2]
    exact (corner_perm P a b c (P v)).symm

/-- Positive physical area at `u = 0` gives a nonzero edge cross product. -/
theorem cross_ne_of_area (f : LiteralStellarBirth.EFacet)
    (h : 0<PointwiseEvaluation.value 0 (LiteralBodyCertificate.physicalArea f)) :
    sq3 (cross3 (sub3 (f.value 0).p1 (f.value 0).p0) (sub3 (f.value 0).p2 (f.value 0).p0))≠0 := by
  intro h0
  obtain ⟨_,_,hz⟩ := sq3_zero h0
  have e : PointwiseEvaluation.value 0 (LiteralBodyCertificate.physicalArea f)=
      (cross3 (sub3 (f.value 0).p1 (f.value 0).p0) (sub3 (f.value 0).p2 (f.value 0).p0)).z/
        (2*PointwiseEvaluation.value 0 f.normal.z) := by
    show PointwiseEvaluation.value 0 (((f.p1.x-f.p0.x)*(f.p2.y-f.p0.y)-(f.p1.y-f.p0.y)*(f.p2.x-f.p0.x))/
      (2*f.normal.z))=_
    rw [PointwiseEvaluation.value_div,PointwiseEvaluation.value_sub,PointwiseEvaluation.value_mul,
      PointwiseEvaluation.value_mul,PointwiseEvaluation.value_sub,PointwiseEvaluation.value_sub,
      PointwiseEvaluation.value_sub,PointwiseEvaluation.value_sub,PointwiseEvaluation.value_mul,
      PointwiseEvaluation.value_two]
    rfl
  have z : (0:Rat)/(2*PointwiseEvaluation.value 0 f.normal.z)=0 := by rw [Rat.div_def,Rat.zero_mul]
  rw [e,hz,z] at h
  exact Rat.lt_irrefl h

end ConvexUnfolding.SectionI.Val
