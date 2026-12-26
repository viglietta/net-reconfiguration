module

public import ConvexUnfolding.Nets.Validation.RefBridge

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# (G), abstract part: injectivity and vertex support from a classified cell list

Module `ConvexUnfolding.Nets.Validation.RefCells`.

Setting (all as hypotheses; `ConvexUnfolding.Nets.Validation.RefRows` supplies them for the actual construction):
`P : Nat → Q3` (the reference vertex map), `out` (F's fixed output, with `FixedSupports out` and the
strict cross support of the source samples `hts`), `hts` a `YOrder (rootY,0)` list of length `n`,
and a cell list `C` such that every label `< 901+n` is a corner label of a cell of `C`, the points of
a cell's labels are the corners of its facet at `u = 0`, and every cell is either
* a **source cell** (`SrcCell`): labels in `SourceRows.labels 2 285 n`, reference corners given by
  `srcPt`, F's support of the fixed points and the `VertexSupport` of the source vertices; or
* a **fixed cell** (`FixCell`): a rotation of a non-parent facet `out[k]`, `k ≥ 1`, whose labels are
  the shifted rotated `labels14[k]`, and which carries no source label `285+i`, `i < n`.

**What is proved.**
* `vertex_class`: every label `v < 901+n` is either a source label with `P v` the sample point
  `samplePoint hts[v-285]`, or a shifted `labels14` label `j` with `P v` F's `ECornerAt` corner;
* `cells_inj`: `P` is injective on labels `< 901+n` (source samples: strictly decreasing `y`;
  fixed/fixed: F's `corner_point_iff_label`; fixed/source: strict cross support, or the three roots);
* `cells_support`: every cell's facet at `u = 0` has `signedSide ≤ 0` at every `P v`, with equality
  exactly at its corners.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Val

open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionC ConvexUnfolding.SectionD
open ConvexUnfolding.SectionC.SourceReferenceGradients (Sample samplePoint YOrder)
open ConvexUnfolding.SectionC.SourceCurvatureCycle (origin port)
open ConvexUnfolding.SectionC.SourcePlacement (rootY)
open ConvexUnfolding.SectionD.SourceReferencePlanes (vertices)
open ConvexUnfolding.SectionD.SourceFanReferenceSupport (signedSide VertexSupport)
open ConvexUnfolding.SectionC.PairedHistory (Cell)
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.SectionC.FixedGuardData (labels14)
open ConvexUnfolding.SectionI.FixedSupportCompletion (FixedSupports fixedPoints IsCorner corners_mem ECornerAt
  labels14_zero)

/-- A source cell of the reference (see the module docstring). -/
def SrcCell (out : List LiteralStellarBirth.EFacet) (hts : List Sample) (n : Nat) (c : Cell) : Prop :=
  c.labels∈SourceRows.labels 2 285 n ∧
  (c.facet.value 0).p0=srcPt (rootY,0) hts 2 285 c.labels.1 ∧
  (c.facet.value 0).p1=srcPt (rootY,0) hts 2 285 c.labels.2.1 ∧
  (c.facet.value 0).p2=srcPt (rootY,0) hts 2 285 c.labels.2.2 ∧
  (∀ p, p∈fixedPoints out → signedSide (c.facet.value 0) p≤0 ∧
    (signedSide (c.facet.value 0) p=0 ↔
      p=(c.facet.value 0).p0 ∨ p=(c.facet.value 0).p1 ∨ p=(c.facet.value 0).p2)) ∧
  VertexSupport (c.facet.value 0) (vertices ((rootY,0)::hts))

/-- A fixed cell of the reference (see the module docstring). -/
def FixCell (out : List LiteralStellarBirth.EFacet) (n : Nat) (c : Cell) : Prop :=
  (∀ i, i<n → 285+i≠c.labels.1 ∧ 285+i≠c.labels.2.1 ∧ 285+i≠c.labels.2.2) ∧
  ∃ (k : Nat) (t : CyclicHistory.Turn) (u : HistoryPlan.Labels) (f : LiteralStellarBirth.EFacet),
    1≤k ∧ out[k]?=some f ∧ labels14[k]?=some u ∧
    c.labels=HistoryPlan.rotateLabels t (HistoryPlan.mapLabels (sourceShift n) u) ∧
    c.facet=CyclicHistory.rotate t f

theorem srcPt_src (hts : List Sample) (v : Nat) (h : 285≤v) :
    srcPt (rootY,0) hts 2 285 v=samplePoint (hts.getD (v-285) (0,0)) := by
  have h0 : v≠0 := by omega
  have h1 : v≠1 := by omega
  have h2 : v≠2 := by omega
  simp only [srcPt,h0,h1,h2,↓reduceIte]

/-- **Classification of the labels.** -/
theorem vertex_class (n : Nat) (P : Nat → Q3) (out : List LiteralStellarBirth.EFacet) (hts : List Sample)
    (C : List Cell) (hsup : FixedSupports out)
    (hP : ∀ c, c∈C → P c.labels.1=(c.facet.value 0).p0 ∧ P c.labels.2.1=(c.facet.value 0).p1 ∧
      P c.labels.2.2=(c.facet.value 0).p2)
    (hcov : ∀ v, v<901+n → ∃ c, c∈C ∧ (v=c.labels.1 ∨ v=c.labels.2.1 ∨ v=c.labels.2.2))
    (hcls : ∀ c, c∈C → SrcCell out hts n c ∨ FixCell out n c) (v : Nat) (hv : v<901+n) :
    (285≤v ∧ v<285+n ∧ P v=samplePoint (hts.getD (v-285) (0,0))) ∨
    (¬(285≤v ∧ v<285+n) ∧ ∃ (k : Nat) (f : LiteralStellarBirth.EFacet) (u : HistoryPlan.Labels) (j : Nat),
      out[k]?=some f ∧ labels14[k]?=some u ∧ v=sourceShift n j ∧ ECornerAt f u j (P v)) := by
  obtain ⟨c,hc,hvc⟩ := hcov v hv
  obtain ⟨p0,p1,p2⟩ := hP c hc
  rcases hcls c hc with ⟨hlab,e0,e1,e2,_,_⟩|⟨hfree,k,t,u,f,hk,hf,hu,hlc,hfc⟩
  · have hPv : P v=srcPt (rootY,0) hts 2 285 v := by
      rcases hvc with rfl|rfl|rfl
      · rw [p0,e0]
      · rw [p1,e1]
      · rw [p2,e2]
    have hr := srcLabels_range n 2 285 c.labels hlab v hvc
    by_cases hs : 285≤v ∧ v<285+n
    · exact Or.inl ⟨hs.1,hs.2,by rw [hPv,srcPt_src hts v hs.1]⟩
    · refine Or.inr ⟨hs,?_⟩
      have hlen := hsup.1
      have h0 : 0<out.length := by omega
      obtain ⟨_,hpar,_⟩ := hsup
      have hget : out[0]?=some (out[0]'h0) := List.getElem?_eq_getElem h0
      obtain ⟨q0,q1,q2⟩ := hpar _ hget
      refine ⟨0,out[0]'h0,(0,1,2),v,hget,labels14_zero,?_,?_⟩
      · have : v<285 := by omega
        exact (shift_low n v this).symm
      · have hv3 : v=0 ∨ v=1 ∨ v=2 := by omega
        rcases hv3 with rfl|rfl|rfl
        · exact Or.inl ⟨rfl,by rw [q0,hPv]; rfl⟩
        · exact Or.inr (Or.inl ⟨rfl,by rw [q1,hPv]; rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl,by rw [q2,hPv]; rfl⟩)
  · have hns : ¬(285≤v ∧ v<285+n) := by
      intro hs
      have := hfree (v-285) (by omega)
      have e : 285+(v-285)=v := by omega
      rw [e] at this
      rcases hvc with h|h|h
      · exact this.1 h
      · exact this.2.1 h
      · exact this.2.2 h
    refine Or.inr ⟨hns,?_⟩
    have hlm := HistoryPlan.rotateLabels_map (sourceShift n) t u
    rw [hlm] at hlc
    rw [hlc,hfc] at p0 p1 p2
    rw [hlc] at hvc
    obtain ⟨j,hj,hec⟩ := ecorner_of_rot t u f P (sourceShift n) p0 p1 p2 v hvc
    exact ⟨k,f,u,j,hf,hu,hj,hec⟩

/-- Every reference vertex is a fixed point or a source sample point. -/
theorem vertex_mem (n : Nat) (P : Nat → Q3) (out : List LiteralStellarBirth.EFacet) (hts : List Sample)
    (C : List Cell) (hsup : FixedSupports out) (hlen : hts.length=n)
    (hP : ∀ c, c∈C → P c.labels.1=(c.facet.value 0).p0 ∧ P c.labels.2.1=(c.facet.value 0).p1 ∧
      P c.labels.2.2=(c.facet.value 0).p2)
    (hcov : ∀ v, v<901+n → ∃ c, c∈C ∧ (v=c.labels.1 ∨ v=c.labels.2.1 ∨ v=c.labels.2.2))
    (hcls : ∀ c, c∈C → SrcCell out hts n c ∨ FixCell out n c) (v : Nat) (hv : v<901+n) :
    P v∈fixedPoints out ∨ P v∈hts.map samplePoint := by
  rcases vertex_class n P out hts C hsup hP hcov hcls v hv with ⟨h1,h2,h3⟩|⟨_,k,f,u,j,hf,_,_,hec⟩
  · right
    rw [h3]
    have hi : v-285<hts.length := by omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.mem_map_of_mem (List.getElem_mem hi)
  · left
    obtain ⟨m0,m1,m2⟩ := corners_mem out k f hf
    rcases hec with ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩ <;> rw [←e]
    · exact m0
    · exact m1
    · exact m2

/-- **Injectivity of the reference vertex map.** -/
theorem cells_inj (n : Nat) (P : Nat → Q3) (out : List LiteralStellarBirth.EFacet) (hts : List Sample)
    (C : List Cell) (hsup : FixedSupports out)
    (hc1 : ∀ (i : Nat) (f : LiteralStellarBirth.EFacet), out[i]?=some f → 1≤i →
      ∀ q, q∈hts → signedSide (f.value 0) (samplePoint q)<0)
    (hY : YOrder (rootY,0) hts) (hlen : hts.length=n)
    (hP : ∀ c, c∈C → P c.labels.1=(c.facet.value 0).p0 ∧ P c.labels.2.1=(c.facet.value 0).p1 ∧
      P c.labels.2.2=(c.facet.value 0).p2)
    (hcov : ∀ v, v<901+n → ∃ c, c∈C ∧ (v=c.labels.1 ∨ v=c.labels.2.1 ∨ v=c.labels.2.2))
    (hcls : ∀ c, c∈C → SrcCell out hts n c ∨ FixCell out n c) :
    ∀ v w, v<901+n → w<901+n → P v=P w → v=w := by
  -- a fixed corner is never a source sample point
  have mixed : ∀ (k : Nat) (f : LiteralStellarBirth.EFacet) (u : HistoryPlan.Labels) (j : Nat) (q : Sample),
      out[k]?=some f → ECornerAt f u j (samplePoint q) → q∈hts → False := by
    intro k f u j q hf hec hq
    by_cases hk : 1≤k
    · have hneg := hc1 k f hf hk q hq
      have hz := fixed_own_zero out hsup k f hf
      rcases hec with ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩
      · rw [←e,hz.1] at hneg; exact absurd hneg (by decide)
      · rw [←e,hz.2.1] at hneg; exact absurd hneg (by decide)
      · rw [←e,hz.2.2] at hneg; exact absurd hneg (by decide)
    · have hk0 : k=0 := by omega
      subst hk0
      obtain ⟨q0,q1,q2⟩ := hsup.2.1 f hf
      have hlt := yorder_lt _ _ hY q hq
      rcases hec with ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩
      · rw [q0] at e
        have := congrArg Q3.x e
        change (0:Rat)=1/2 at this
        grind
      · rw [q1] at e
        have := congrArg Q3.x e
        change (1:Rat)=1/2 at this
        grind
      · rw [q2] at e
        have := congrArg Q3.y e
        change rootY=q.1 at this
        rw [this] at hlt
        exact Rat.lt_irrefl hlt
  intro v w hv hw hvw
  have hcl := vertex_class n P out hts C hsup hP hcov hcls
  rcases hcl v hv with ⟨a1,a2,a3⟩|⟨a1,k,f,u,j,hf,hu,hj,hec⟩ <;>
    rcases hcl w hw with ⟨b1,b2,b3⟩|⟨b1,k',g,u',j',hg,hu',hj',hec'⟩
  · rw [a3,b3] at hvw
    have hy := congrArg Q3.y hvw
    change (hts.getD (v-285) (0,0)).1=(hts.getD (w-285) (0,0)).1 at hy
    have := yorder_getD_inj _ _ hY (v-285) (w-285) (by omega) (by omega) hy
    omega
  · exfalso
    have hi : v-285<hts.length := by omega
    have hq : hts.getD (v-285) (0,0)∈hts := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
      exact List.getElem_mem hi
    rw [←hvw,a3] at hec'
    exact mixed k' g u' j' _ hg hec' hq
  · exfalso
    have hi : w-285<hts.length := by omega
    have hq : hts.getD (w-285) (0,0)∈hts := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
      exact List.getElem_mem hi
    rw [hvw,b3] at hec
    exact mixed k f u j _ hf hec hq
  · have hiff := hsup.2.2.2.2.2.2.2.2 k k' f g u u' hf hg hu hu' j j' (P v) (P w) hec hec'
    have hjj := hiff.mp hvw
    rw [hj,hj',hjj]

/-- **Vertex support of every cell** over all reference vertices. -/
theorem cells_support (n : Nat) (P : Nat → Q3) (out : List LiteralStellarBirth.EFacet) (hts : List Sample)
    (C : List Cell) (hsup : FixedSupports out)
    (hc1 : ∀ (i : Nat) (f : LiteralStellarBirth.EFacet), out[i]?=some f → 1≤i →
      ∀ q, q∈hts → signedSide (f.value 0) (samplePoint q)<0)
    (hlen : hts.length=n)
    (hP : ∀ c, c∈C → P c.labels.1=(c.facet.value 0).p0 ∧ P c.labels.2.1=(c.facet.value 0).p1 ∧
      P c.labels.2.2=(c.facet.value 0).p2)
    (hcov : ∀ v, v<901+n → ∃ c, c∈C ∧ (v=c.labels.1 ∨ v=c.labels.2.1 ∨ v=c.labels.2.2))
    (hcls : ∀ c, c∈C → SrcCell out hts n c ∨ FixCell out n c) (c : Cell) (hc : c∈C) (v : Nat)
    (hv : v<901+n) :
    signedSide (c.facet.value 0) (P v)≤0 ∧
      (signedSide (c.facet.value 0) (P v)=0 ↔
        P v=(c.facet.value 0).p0 ∨ P v=(c.facet.value 0).p1 ∨ P v=(c.facet.value 0).p2) := by
  have hm := vertex_mem n P out hts C hsup hlen hP hcov hcls v hv
  rcases hcls c hc with ⟨_,_,_,_,hfix,hsrc⟩|⟨_,k,t,u,f,hk,hf,_,_,hfc⟩
  · rcases hm with hm|hm
    · exact hfix _ hm
    · apply hsrc
      obtain ⟨q,hq,e⟩ := List.mem_map.mp hm
      rw [←e]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hq)))
  · rw [hfc]
    apply fixed_cell_support out hsup (hts.map samplePoint) _ k hk f hf t (P v) hm
    intro i g hg hi p hp
    obtain ⟨q,hq,e⟩ := List.mem_map.mp hp
    rw [←e]
    exact hc1 i g hg hi q hq

end ConvexUnfolding.SectionI.Val
