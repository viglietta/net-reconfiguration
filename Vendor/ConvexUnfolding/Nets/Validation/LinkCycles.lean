module

public import ConvexUnfolding.Nets.Validation.CycleSub

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# (C) Link cycles of `fullLabels N`, and Theorem V reduced to (G), (B), (K)

Module `ConvexUnfolding.Nets.Validation.LinkCycles`.

**What is proved.**
* `link_cycles`: for every `N ≥ 1` and every face list `fs` that is a permutation of the sorted
  triples `FL N` of `fullLabels N`, every vertex `a < 901 + N` has a `LinkCycle` in `fs`.
  There are three classes of vertex:
  - Fixed vertices (`3 ≤ a < 285` or `285+N ≤ a ≤ 900+N`): the kernel-checked cycles
    `fixedCycles` of the frozen reference, pushed through the monotone injective `sourceShift N`
    (`fixed_link`).
  - Roots `0, 1, 2`: the kernel-checked root path followed by the source chain `285, …, 284+N`
    (for root 2, followed by `285` only) (`root_link`).
  - Source `285+k`: `[prev, 0, 286+k, 1]`, or `[prev, 0, 1]` for the last source
    (`source_link`).
* `faces_perm`: the face labels of `Con.physicalBody H x` are a permutation of `FL (srcN x)`.
* `theoremV_of_gaps`: `TheoremVSpec (Con.bodyData H)` for every `H` from (G), (B), (K) alone.
  (D) (`ConvexUnfolding.Nets.Validation.DistinctFaces`) and (C) are theorems.

`N ≥ 1` is used; valid words have `srcN x ≥ 1`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Val

open ConvexUnfolding.BinaryTarget

/-! ## 1. Soundness of the Bool checkers -/

theorem not_mem_of_contains {l : List Nat} {x : Nat} (h : l.contains x=false) : x∉l := by
  intro hm
  have : l.contains x=true := List.contains_iff_mem.mpr hm
  rw [h] at this; cases this

theorem subS_sound : ∀ (f : Nat) (xs ys : List Nat), subS f xs ys=true → ∀ x, x∈xs → x∈ys
  | 0, _, _, h => by simp [subS] at h
  | _+1, [], _, _ => by intro x hx; simp at hx
  | _+1, _::_, [], h => by simp [subS] at h
  | f+1, x::xs, y::ys, h => by
    intro z hz
    unfold subS at h
    by_cases e : x=y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true e)] at h
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [e]; exact List.mem_cons_self ..
      · exact subS_sound f xs (y::ys) h z hz
    · rw [ite_eq_right_of_eq_false _ _ (eq_false e)] at h
      by_cases l : y<x
      · rw [ite_eq_left_of_eq_true _ _ (eq_true l)] at h
        exact List.mem_cons_of_mem _ (subS_sound f (x::xs) ys h z hz)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false l)] at h; cases h

theorem allDistinct_nodup : ∀ l : List Nat, allDistinct l=true → l.Nodup
  | [], _ => List.nodup_nil
  | x::xs, h => by
    simp only [allDistinct,Bool.and_eq_true,Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨not_mem_of_contains h.1,allDistinct_nodup xs h.2⟩

theorem allCyc_get : ∀ (v : Nat) (cs : List (List Nat)), allCyc v cs=true →
    ∀ i, i<cs.length → cycOK (v+i) (cs.getD i [])=true
  | _, [], _ => by intro i hi; simp at hi
  | v, c::cs, h => by
    intro i hi
    simp only [allCyc,Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := allCyc_get (v+1) cs h.2 i (by simp at hi; omega)
      rw [show v+(i+1)=v+1+i by omega]
      simpa using this

theorem allReq_mem : ∀ (v : Nat) (cs : List (List Nat)) (i : Nat), i<cs.length →
    ∀ k, k∈cycKeys (v+i) (cs.getD i []) → k∈allReq v cs
  | _, [], _, hi => by simp at hi
  | v, c::cs, i, hi => by
    intro k hk
    simp only [allReq,List.mem_append]
    cases i with
    | zero => left; simpa using hk
    | succ i =>
      right
      apply allReq_mem (v+1) cs i (by simp at hi; omega)
      rw [show v+1+i=v+(i+1) by omega]
      simpa using hk

theorem tkey_inj (s t : FacetLabel) (hs : s.a<1000 ∧ s.b<1000 ∧ s.c<1000)
    (ht : t.a<1000 ∧ t.b<1000 ∧ t.c<1000) (h : tkey s=tkey t) : s=t := by
  unfold tkey at h
  obtain ⟨a,b,c⟩ := s
  obtain ⟨a',b',c'⟩ := t
  simp only at hs ht h
  simp only [FacetLabel.mk.injEq]
  omega

theorem sortLabel_bound (x y z : Nat) (h : x≤900 ∧ y≤900 ∧ z≤900) :
    (Con.sortLabel (x,y,z)).a<1000 ∧ (Con.sortLabel (x,y,z)).b<1000 ∧ (Con.sortLabel (x,y,z)).c<1000 := by
  have := sortLabel_mem x y z
  omega

/-- Every required key is the key of a retained base face. -/
theorem req_base (k : Nat) (hk : k∈reqKeys) :
    ∃ t, t∈baseFaces ∧ tkey (Con.sortLabel t)=k := by
  rw [reqKeys_eq] at hk
  have h1 := (msortF_perm 15 reqKeysLit).mem_iff.mpr hk
  have h2 := subS_sound _ _ _ req_sub k h1
  have h3 := (msortF_perm 12 baseKeysLit).mem_iff.mp h2
  rw [←baseKeys_eq] at h3
  obtain ⟨t,ht,e⟩ := List.mem_map.mp h3
  exact ⟨t,ht,e⟩

theorem base_le (t : SectionC.HistoryPlan.Labels) (ht : t∈baseFaces) :
    t.1≤900 ∧ t.2.1≤900 ∧ t.2.2≤900 := by
  have := List.all_eq_true.mp base_bound t ht
  simpa using this

/-- From a required key with bounded entries to a base face with that sorted triple. -/
theorem base_face_of_key (x y z : Nat) (hb : x≤900 ∧ y≤900 ∧ z≤900)
    (hk : tkey (Con.sortLabel (x,y,z))∈reqKeys) :
    ∃ t, t∈baseFaces ∧ Con.sortLabel t=Con.sortLabel (x,y,z) := by
  obtain ⟨t,ht,e⟩ := req_base _ hk
  refine ⟨t,ht,tkey_inj _ _ ?_ (sortLabel_bound x y z hb) e⟩
  obtain ⟨a,b,c⟩ := t
  exact sortLabel_bound a b c (base_le _ ht)

/-! ## 2. The fixed cycles and root paths as base-face statements -/

theorem fixed_cycle (v : Nat) (h3 : 3≤v) (h9 : v≤900) :
    3≤(fixedCycles.getD (v-3) []).length ∧ (fixedCycles.getD (v-3) []).Nodup ∧
    v∉fixedCycles.getD (v-3) [] ∧ (∀ w, w∈fixedCycles.getD (v-3) [] → w≤900) ∧
    ∀ m, m<(fixedCycles.getD (v-3) []).length → ∃ t, t∈baseFaces ∧
      Con.sortLabel t=Con.sortLabel (v,(fixedCycles.getD (v-3) []).getD m 0,
        (fixedCycles.getD (v-3) []).getD (nxt (fixedCycles.getD (v-3) []).length m) 0) := by
  have hok := allCyc_get 3 fixedCycles cycles_ok.1 (v-3) (by rw [cycles_ok.2]; omega)
  rw [show 3+(v-3)=v by omega] at hok
  generalize hc : fixedCycles.getD (v-3) []=c at hok ⊢
  simp only [cycOK,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    List.all_eq_true] at hok
  obtain ⟨⟨⟨hl,hd⟩,hv⟩,hall⟩ := hok
  refine ⟨hl,allDistinct_nodup _ hd,not_mem_of_contains hv,hall,?_⟩
  intro m hm
  have hmem : ∀ j, j<c.length → c.getD j 0≤900 := fun j hj => hall _ (getD_mem_of_lt _ _ hj)
  apply base_face_of_key _ _ _ ⟨h9,hmem m hm,hmem _ (nxt_lt _ _ (by omega))⟩
  unfold reqKeys
  simp only [List.mem_append]
  left; left; left
  apply allReq_mem 3 fixedCycles (v-3) (by rw [cycles_ok.2]; omega)
  rw [show 3+(v-3)=v by omega,hc]
  unfold cycKeys
  exact List.mem_map.mpr ⟨m,List.mem_range.mpr hm,rfl⟩

theorem root_path_face (r : Nat) (p : List Nat) (hr : r≤2)
    (hp : p=(if r=0 then rootPath0 else if r=1 then rootPath1 else rootPath2))
    (hb : ∀ w, w∈p → w<285) (m : Nat) (hm : m+1<p.length) :
    ∃ t, t∈baseFaces ∧ Con.sortLabel t=Con.sortLabel (r,p.getD m 0,p.getD (m+1) 0) := by
  have e1 := hb _ (getD_mem_of_lt p m (by omega))
  have e2 := hb _ (getD_mem_of_lt p (m+1) hm)
  apply base_face_of_key _ _ _ ⟨by omega,by omega,by omega⟩
  unfold reqKeys
  simp only [List.mem_append]
  have hk : tkey (Con.sortLabel (r,p.getD m 0,p.getD (m+1) 0))∈pathKeys r p := by
    unfold pathKeys
    exact List.mem_map.mpr ⟨m,List.mem_range.mpr (by omega),rfl⟩
  by_cases h0 : r=0
  · subst h0; simp only [↓reduceIte] at hp; subst hp; left; left; right; exact hk
  by_cases h1 : r=1
  · subst h1; simp only [↓reduceIte] at hp; subst hp; left; right; exact hk
  have h2 : r=2 := by omega
  subst h2; simp only [show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,↓reduceIte] at hp
  subst hp; right; exact hk


/-! ## 3. Faces of `fullLabels N` -/

/-- The sorted face triples of `fullLabels N`. -/
def FL (N : Nat) : List FacetLabel := (SectionD.SourceReferenceSplice.fullLabels N).map Con.sortLabel

/-- `a b c` (in any order) is a face of `fullLabels N`. -/
def FaceIn (N a b c : Nat) : Prop := Con.sortLabel (a,b,c)∈FL N

/-- `(a,b,c)` is a permutation of `(x,y,z)`. -/
def Perm3 (a b c x y z : Nat) : Prop :=
  (a=x ∧ b=y ∧ c=z) ∨ (a=x ∧ b=z ∧ c=y) ∨ (a=y ∧ b=x ∧ c=z) ∨ (a=y ∧ b=z ∧ c=x) ∨
    (a=z ∧ b=x ∧ c=y) ∨ (a=z ∧ b=y ∧ c=x)

theorem sortLabel_perm3 (a b c x y z : Nat) (h : Perm3 a b c x y z) :
    Con.sortLabel (a,b,c)=Con.sortLabel (x,y,z) := by
  unfold Perm3 at h
  delta Con.sortLabel; simp only [FacetLabel.mk.injEq]; omega

theorem faceIn_of_full (N a b c x y z : Nat) (ht : (x,y,z)∈SectionD.SourceReferenceSplice.fullLabels N)
    (hp : Perm3 a b c x y z) : FaceIn N a b c :=
  List.mem_map.mpr ⟨(x,y,z),ht,(sortLabel_perm3 a b c x y z hp).symm⟩

theorem faceIn_of_base (N : Nat) (t : SectionC.HistoryPlan.Labels) (ht : t∈baseFaces) (x y z : Nat)
    (e : Con.sortLabel t=Con.sortLabel (x,y,z)) :
    FaceIn N (SectionC.FixedGuardConstruction.sourceShift N x)
      (SectionC.FixedGuardConstruction.sourceShift N y) (SectionC.FixedGuardConstruction.sourceShift N z) := by
  have hmem : SectionC.HistoryPlan.mapLabels (SectionC.FixedGuardConstruction.sourceShift N) t∈
      SectionD.SourceReferenceSplice.fullLabels N := by
    unfold SectionD.SourceReferenceSplice.fullLabels
    rw [SectionD.SourceReferenceSplice.splice_mem]
    right
    unfold SectionD.SourceReferenceSplice.fixedLabels
    rw [←List.map_drop]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  refine List.mem_map.mpr ⟨_,hmem,?_⟩
  obtain ⟨t1,t2,t3⟩ := t
  show Con.sortLabel (SectionC.FixedGuardConstruction.sourceShift N t1,
    SectionC.FixedGuardConstruction.sourceShift N t2,SectionC.FixedGuardConstruction.sourceShift N t3)=_
  rw [sortLabel_map_mono _ (sourceShift_mono N),sortLabel_map_mono _ (sourceShift_mono N),e]

/-- Previous source label of the `k`-th source row of `labels p q`. -/
def pvg (p q k : Nat) : Nat := if k=0 then p else q+k-1

theorem labels_rows : ∀ n p q k, k<n →
    (pvg p q k,0,q+k)∈SectionD.SourceRows.labels p q n ∧ (1,pvg p q k,q+k)∈SectionD.SourceRows.labels p q n
  | 0, _, _, _, h => absurd h (by omega)
  | n+1, p, q, k, h => by
    simp only [SectionD.SourceRows.labels,List.mem_cons]
    cases k with
    | zero => simp [pvg]
    | succ k =>
      have := labels_rows n q (q+1) k (by omega)
      have e : pvg p q (k+1)=pvg q (q+1) k := by unfold pvg; split <;> split <;> omega
      rw [e,show q+(k+1)=q+1+k by omega]
      exact ⟨Or.inr (Or.inr this.1),Or.inr (Or.inr this.2)⟩

theorem labels_final : ∀ n p q, (0,1,if n=0 then p else q+n-1)∈SectionD.SourceRows.labels p q n
  | 0, p, _ => by simp [SectionD.SourceRows.labels]
  | n+1, p, q => by
    simp only [SectionD.SourceRows.labels,List.mem_cons]
    right; right
    have := labels_final n q (q+1)
    have e : (if n+1=0 then p else q+(n+1)-1)=(if n=0 then q else q+1+n-1) := by
      split <;> split <;> omega
    rw [e]; exact this

theorem src_mem (N : Nat) (t : SectionC.HistoryPlan.Labels) (h : t∈SectionD.SourceRows.labels 2 285 N) :
    t∈SectionD.SourceReferenceSplice.fullLabels N := by
  unfold SectionD.SourceReferenceSplice.fullLabels
  rw [SectionD.SourceReferenceSplice.splice_mem]
  exact Or.inl h

theorem row_A (N k : Nat) (hk : k<N) : (pvg 2 285 k,0,285+k)∈SectionD.SourceReferenceSplice.fullLabels N :=
  src_mem N _ (labels_rows N 2 285 k hk).1

theorem row_B (N k : Nat) (hk : k<N) : (1,pvg 2 285 k,285+k)∈SectionD.SourceReferenceSplice.fullLabels N :=
  src_mem N _ (labels_rows N 2 285 k hk).2

theorem row_F (N : Nat) (hN : 1≤N) : (0,1,284+N)∈SectionD.SourceReferenceSplice.fullLabels N := by
  have := labels_final N 2 285
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),show 285+N-1=284+N by omega] at this
  exact src_mem N _ this

/-! ## 4. Chains and link cycles -/

def ChainR (R : Nat → Nat → Prop) : List Nat → Prop
  | x::y::r => R x y ∧ ChainR R (y::r)
  | _ => True

theorem getD_eq_getElem' (l : List Nat) (i : Nat) (h : i<l.length) : l.getD i 0=l[i] :=
  (List.getElem_eq_getD (h:=h) 0).symm

theorem chainR_get (R : Nat → Nat → Prop) : ∀ l : List Nat, ChainR R l →
    ∀ m, m+1<l.length → R (l.getD m 0) (l.getD (m+1) 0)
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | x::y::r, h, m, hm => by
    simp only [ChainR] at h
    cases m with
    | zero => exact h.1
    | succ m =>
      have := chainR_get R (y::r) h.2 m (by simp at hm ⊢; omega)
      simpa using this

theorem chainR_of_index (R : Nat → Nat → Prop) : ∀ l : List Nat,
    (∀ m, m+1<l.length → R (l.getD m 0) (l.getD (m+1) 0)) → ChainR R l
  | [], _ => trivial
  | [_], _ => trivial
  | x::y::r, h => by
    refine ⟨h 0 (by simp),chainR_of_index R (y::r) (fun m hm => ?_)⟩
    have := h (m+1) (by simp at hm ⊢; omega)
    simpa using this

theorem chainR_append (R : Nat → Nat → Prop) : ∀ A B : List Nat, ChainR R A → ChainR R B →
    A≠[] → B≠[] → R (A.getD (A.length-1) 0) (B.getD 0 0) → ChainR R (A++B)
  | [], _, _, _, h, _, _ => absurd rfl h
  | [x], B, _, hB, _, hBn, hj => by
    cases B with
    | nil => exact absurd rfl hBn
    | cons y B => exact ⟨by simpa using hj,hB⟩
  | x::y::A, B, hA, hB, _, hBn, hj => by
    simp only [ChainR] at hA
    refine ⟨hA.1,?_⟩
    have := chainR_append R (y::A) B hA.2 hB (by simp) hBn (by simpa using hj)
    simpa using this

theorem chainR_range' (R : Nat → Nat → Prop) : ∀ (n s : Nat), (∀ j, j+1<n → R (s+j) (s+j+1)) →
    ChainR R (List.range' s n)
  | 0, _, _ => trivial
  | 1, _, _ => by simp [List.range', ChainR]
  | n+2, s, h => by
    simp only [List.range']
    refine ⟨by have := h 0 (by omega); simpa using this,?_⟩
    have := chainR_range' R (n+1) (s+1) (fun j hj => by
      have := h (j+1) (by omega); rw [show s+(j+1)=s+1+j by omega] at this; exact this)
    simpa [List.range'] using this

theorem sort3_eq_sortLabel (a b c : Nat) : sort3 a b c=Con.sortLabel (a,b,c) := by
  unfold sort3
  by_cases h1 : a≤b <;> by_cases h2 : b≤c <;> by_cases h3 : a≤c <;> simp only [h1,h2,h3,↓reduceIte] <;>
    (delta Con.sortLabel; simp only [FacetLabel.mk.injEq]; omega)

/-- A link cycle from a chain of faces around `a` closed by one more face. -/
theorem linkCycle_of_chain (N : Nat) (fs : List FacetLabel) (hfs : fs.Perm (FL N)) (a : Nat)
    (cyc : List Nat) (hk : 3≤cyc.length) (hnd : cyc.Nodup) (ha : a∉cyc)
    (hc : ChainR (FaceIn N a) cyc) (hcl : FaceIn N a (cyc.getD (cyc.length-1) 0) (cyc.getD 0 0)) :
    LinkCycle fs a cyc := by
  refine ⟨hk,hnd,ha,fun m hm => ?_⟩
  rw [sort3_eq_sortLabel]
  apply hfs.mem_iff.mpr
  by_cases hl : m+1<cyc.length
  · have e : nxt cyc.length m=m+1 := by unfold nxt; rw [ite_eq_left_of_eq_true _ _ (eq_true hl)]
    rw [e]; exact chainR_get _ cyc hc m hl
  · have e : nxt cyc.length m=0 := by unfold nxt; rw [ite_eq_right_of_eq_false _ _ (eq_false hl)]
    rw [e,show m=cyc.length-1 by omega]; exact hcl

/-- A link cycle from an index-wise face property. -/
theorem linkCycle_of_index (N : Nat) (fs : List FacetLabel) (hfs : fs.Perm (FL N)) (a : Nat)
    (cyc : List Nat) (hk : 3≤cyc.length) (hnd : cyc.Nodup) (ha : a∉cyc)
    (hf : ∀ m, m<cyc.length → FaceIn N a (cyc.getD m 0) (cyc.getD (nxt cyc.length m) 0)) :
    LinkCycle fs a cyc := by
  refine ⟨hk,hnd,ha,fun m hm => ?_⟩
  rw [sort3_eq_sortLabel]
  exact hfs.mem_iff.mpr (hf m hm)


/-! ## 5. The link cycle of every vertex of `fullLabels N` -/

theorem getD_map' (l : List Nat) (f : Nat → Nat) (i : Nat) (h : i<l.length) :
    (l.map f).getD i 0=f (l.getD i 0) := by
  rw [getD_eq_getElem' _ _ (by simpa using h),getD_eq_getElem' _ _ h,List.getElem_map]

theorem shift_low (N w : Nat) (h : w<285) : SectionC.FixedGuardConstruction.sourceShift N w=w := by
  unfold SectionC.FixedGuardConstruction.sourceShift; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]

theorem rp0 : allDistinct rootPath0=true ∧ rootPath0.all (fun w => decide (w<285))=true ∧
    rootPath0.contains 0=false ∧ rootPath0.getD 0 0=1 ∧ rootPath0.getD (rootPath0.length-1) 0=2 ∧
    2≤rootPath0.length := by decide +kernel
theorem rp1 : allDistinct rootPath1=true ∧ rootPath1.all (fun w => decide (w<285))=true ∧
    rootPath1.contains 1=false ∧ rootPath1.getD 0 0=0 ∧ rootPath1.getD (rootPath1.length-1) 0=2 ∧
    2≤rootPath1.length := by decide +kernel
theorem rp2 : allDistinct rootPath2=true ∧ rootPath2.all (fun w => decide (w<285))=true ∧
    rootPath2.contains 2=false ∧ rootPath2.getD 0 0=0 ∧ rootPath2.getD (rootPath2.length-1) 0=1 ∧
    2≤rootPath2.length := by decide +kernel


theorem fixed_link (N : Nat) (fs : List FacetLabel) (hfs : fs.Perm (FL N)) (a : Nat) (ha : (3≤a ∧ a<285) ∨ (285+N≤a ∧ a≤900+N)) : ∃ cyc, LinkCycle fs a cyc := by
  obtain ⟨v,hv3,hv9,hfv⟩ : ∃ v, 3≤v ∧ v≤900 ∧ SectionC.FixedGuardConstruction.sourceShift N v=a := by
    rcases ha with ha | ha
    · exact ⟨a,ha.1,by omega,shift_low N a ha.2⟩
    · refine ⟨a-N,by omega,by omega,?_⟩
      unfold SectionC.FixedGuardConstruction.sourceShift; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; omega
  obtain ⟨hl,hnd,hvn,_,hface⟩ := fixed_cycle v hv3 hv9
  generalize fixedCycles.getD (v-3) []=c at hl hnd hvn hface
  have inj := SectionC.FixedGuardConstruction.sourceShift_injective N
  refine ⟨c.map (SectionC.FixedGuardConstruction.sourceShift N),
    linkCycle_of_index N fs hfs a _ (by simpa using hl) (nodup_map_of_inj _ c (fun _ _ e => inj e) hnd) ?_ ?_⟩
  · intro hm
    obtain ⟨w,hw,e⟩ := List.mem_map.mp hm
    rw [←hfv] at e
    exact hvn (inj e ▸ hw)
  · intro m hm
    rw [List.length_map] at hm ⊢
    obtain ⟨t,ht,e⟩ := hface m hm
    have := faceIn_of_base N t ht v _ _ e
    rw [hfv] at this
    rw [getD_map' _ _ _ hm,getD_map' _ _ _ (nxt_lt _ _ (by omega))]
    exact this

theorem root_link_gen (N : Nat) (fs : List FacetLabel) (hfs : fs.Perm (FL N)) (r : Nat) (hr : r≤2) (P T : List Nat)
    (hP : P=(if r=0 then rootPath0 else if r=1 then rootPath1 else rootPath2))
    (hPnd : P.Nodup) (hPb : ∀ w, w∈P → w<285) (hrP : r∉P) (hPl : 2≤P.length)
    (hTn : T≠[]) (hTb : ∀ w, w∈T → 285≤w) (hTnd : T.Nodup) (hTc : ChainR (FaceIn N r) T)
    (hj : FaceIn N r (P.getD (P.length-1) 0) (T.getD 0 0))
    (hcl : FaceIn N r (T.getD (T.length-1) 0) (P.getD 0 0)) : ∃ cyc, LinkCycle fs r cyc := by
  have hTl : 1≤T.length := by cases T with | nil => exact absurd rfl hTn | cons _ _ => simp
  have hPc : ChainR (FaceIn N r) P := by
    apply chainR_of_index
    intro m hm
    obtain ⟨t,ht,e⟩ := root_path_face r P hr hP hPb m hm
    have := faceIn_of_base N t ht r _ _ e
    rwa [shift_low N r (by omega),shift_low N _ (hPb _ (getD_mem_of_lt _ _ (by omega))),
      shift_low N _ (hPb _ (getD_mem_of_lt _ _ hm))] at this
  refine ⟨P++T,linkCycle_of_chain N fs hfs r _ (by simp; omega) ?_ ?_
    (chainR_append _ P T hPc hTc (by intro h; rw [h] at hPl; simp at hPl) hTn hj) ?_⟩
  · rw [List.nodup_append]
    refine ⟨hPnd,hTnd,fun a ha b hb e => ?_⟩
    have := hPb a ha; have := hTb b hb; omega
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact hrP h
    · have := hTb r h; omega
  · have e1 : (P++T).getD ((P++T).length-1) 0=T.getD (T.length-1) 0 := by
      rw [getD_eq_getElem' _ _ (by simp; omega),getD_eq_getElem' _ _ (by omega),
        List.getElem_append_right (by simp; omega)]
      congr 1; simp; omega
    have e2 : (P++T).getD 0 0=P.getD 0 0 := by
      rw [getD_eq_getElem' _ _ (by simp; omega),getD_eq_getElem' _ _ (by omega),
        List.getElem_append_left (by omega)]
    rw [e1,e2]; exact hcl

theorem tail_facts (N : Nat) (hN : 1≤N) : (List.range' 285 N)≠[] ∧ (∀ w, w∈List.range' 285 N → 285≤w) ∧
    (List.range' 285 N).Nodup ∧ (List.range' 285 N).getD 0 0=285 ∧
    (List.range' 285 N).getD ((List.range' 285 N).length-1) 0=284+N := by
  refine ⟨?_,fun w hw => (List.mem_range'_1.mp hw).1,List.nodup_range' 1 (by decide),?_,?_⟩
  · intro h; have := congrArg List.length h; simp at this; omega
  · rw [getD_eq_getElem' _ _ (by simp; omega),List.getElem_range']
  · rw [getD_eq_getElem' _ _ (by simp; omega),List.getElem_range']; simp; omega

theorem root_link (N : Nat) (hN : 1≤N) (fs : List FacetLabel) (hfs : fs.Perm (FL N)) (r : Nat) (hr : r≤2) : ∃ cyc, LinkCycle fs r cyc := by
  obtain ⟨tn,tb,tnd,th,tl⟩ := tail_facts N hN
  have hrowA0 := row_A N 0 (by omega)
  have hrowB0 := row_B N 0 (by omega)
  have hrowF := row_F N hN
  simp only [pvg,↓reduceIte] at hrowA0 hrowB0
  have chainA : ChainR (FaceIn N 0) (List.range' 285 N) := chainR_range' _ N 285 (fun j hj => by
    have := row_A N (j+1) hj
    exact faceIn_of_full N 0 _ _ _ _ _ this (by unfold Perm3 pvg; simp; omega))
  have chainB : ChainR (FaceIn N 1) (List.range' 285 N) := chainR_range' _ N 285 (fun j hj => by
    have := row_B N (j+1) hj
    exact faceIn_of_full N 1 _ _ _ _ _ this (by unfold Perm3 pvg; simp; omega))
  have mem285 : (285:Nat)≠0 := by decide
  by_cases h0 : r=0
  · subst h0
    obtain ⟨d,b,c,s,l,len⟩ := rp0
    simp only [List.all_eq_true,decide_eq_true_eq] at b
    refine root_link_gen N fs hfs 0 (by omega) rootPath0 _ (by simp) (allDistinct_nodup _ d) b
      (not_mem_of_contains c) len tn tb tnd chainA ?_ ?_
    · rw [l,th]; exact faceIn_of_full N 0 2 285 2 0 285 hrowA0 (by unfold Perm3; omega)
    · rw [s,tl]; exact faceIn_of_full N 0 _ 1 0 1 (284+N) hrowF (by unfold Perm3; omega)
  by_cases h1 : r=1
  · subst h1
    obtain ⟨d,b,c,s,l,len⟩ := rp1
    simp only [List.all_eq_true,decide_eq_true_eq] at b
    refine root_link_gen N fs hfs 1 (by omega) rootPath1 _ (by simp) (allDistinct_nodup _ d) b
      (not_mem_of_contains c) len tn tb tnd chainB ?_ ?_
    · rw [l,th]; exact faceIn_of_full N 1 2 285 1 2 285 hrowB0 (by unfold Perm3; omega)
    · rw [s,tl]; exact faceIn_of_full N 1 _ 0 0 1 (284+N) hrowF (by unfold Perm3; omega)
  have h2 : r=2 := by omega
  subst h2
  obtain ⟨d,b,c,s,l,len⟩ := rp2
  simp only [List.all_eq_true,decide_eq_true_eq] at b
  refine root_link_gen N fs hfs 2 (by omega) rootPath2 [285] (by simp) (allDistinct_nodup _ d) b
    (not_mem_of_contains c) len (by simp) (by simp) (by simp) trivial ?_ ?_
  · rw [l]; exact faceIn_of_full N 2 1 285 1 2 285 hrowB0 (by unfold Perm3; omega)
  · rw [s]; exact faceIn_of_full N 2 285 0 2 0 285 hrowA0 (by unfold Perm3; omega)

theorem source_link (N : Nat) (hN : 1≤N) (fs : List FacetLabel) (hfs : fs.Perm (FL N)) (k : Nat) (hk : k<N) : ∃ cyc, LinkCycle fs (285+k) cyc := by
  have hp : pvg 2 285 k=2 ∨ (285≤pvg 2 285 k ∧ pvg 2 285 k<285+k) := by unfold pvg; split <;> omega
  have hA := row_A N k hk
  have hB := row_B N k hk
  by_cases hk1 : k+1<N
  · have hA' := row_A N (k+1) hk1
    have hB' := row_B N (k+1) hk1
    refine ⟨[pvg 2 285 k,0,286+k,1],linkCycle_of_chain N fs hfs _ _ (by simp) ?_ ?_ ?_ ?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,or_false,not_or,List.nodup_nil,
        and_true,not_false_eq_true]
      omega
    · simp only [List.mem_cons,List.mem_nil_iff,or_false]; omega
    · refine ⟨faceIn_of_full N _ _ _ _ _ _ hA (by unfold Perm3; omega),
        faceIn_of_full N _ _ _ _ _ _ hA' (by unfold Perm3 pvg; simp; omega),
        faceIn_of_full N _ _ _ _ _ _ hB' (by unfold Perm3 pvg; simp; omega),trivial⟩
    · show FaceIn N (285+k) 1 (pvg 2 285 k)
      exact faceIn_of_full N _ _ _ _ _ _ hB (by unfold Perm3; omega)
  · have hF := row_F N hN
    rw [show 284+N=285+k by omega] at hF
    refine ⟨[pvg 2 285 k,0,1],linkCycle_of_chain N fs hfs _ _ (by simp) ?_ ?_ ?_ ?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,or_false,not_or,List.nodup_nil,
        and_true,not_false_eq_true]
      omega
    · simp only [List.mem_cons,List.mem_nil_iff,or_false]; omega
    · exact ⟨faceIn_of_full N _ _ _ _ _ _ hA (by unfold Perm3; omega),
        faceIn_of_full N _ _ _ _ _ _ hF (by unfold Perm3; omega),trivial⟩
    · show FaceIn N (285+k) 1 (pvg 2 285 k)
      exact faceIn_of_full N _ _ _ _ _ _ hB (by unfold Perm3; omega)

/-- **(C) Link cycles.** For every `N ≥ 1` and every face list `fs` that is a permutation of
the sorted triples of `fullLabels N`, every vertex `a < 901 + N` has a link cycle in `fs`. -/
theorem link_cycles (N : Nat) (hN : 1≤N) (fs : List FacetLabel) (hfs : fs.Perm (FL N)) : ∀ a, a<901+N → ∃ cyc, LinkCycle fs a cyc := by
  intro a ha
  by_cases h2 : a≤2
  · exact root_link N hN fs hfs a h2
  by_cases hs : 285≤a ∧ a<285+N
  · have := source_link N hN fs hfs (a-285) (by omega)
    rwa [show 285+(a-285)=a by omega] at this
  · exact fixed_link N fs hfs a (by omega)


/-! ## 6. (D) and (C) discharged in the reduction -/

/-- The face labels of the frozen body are a permutation of the sorted triples of `fullLabels N`. -/
theorem faces_perm (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) :
    ((Con.physicalBody H x).faces.map Prod.fst).Perm (FL (Interface.srcN x)) := by
  obtain ⟨o,hr,_⟩ := Con.reference_spec H x src hx
  obtain ⟨o',hp,_,_,_,_,_,hread,_⟩ :=
    Con.construct_spec x src hx (SectionB.FiniteSchedule.compressionBits (H x))
      (1/SectionC.DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x)))
  have e : o'=o := Option.some.inj (hp.symm.trans hr)
  subst e
  have hsp := Con.physicalBody_spec H x src hx o' hr
  have hperm := hsp.2.2.2.2.2.1.map Prod.fst
  refine hperm.trans ?_
  rw [List.map_map]
  have hfl := hsp.2.2.2.2.2.2.2.2.1
  have hl : (Con.facetLabels o').length=o'.facets.length := (Con.readFaces_zip _ _ _ hread).1
  have : (Prod.fst ∘ Con.facetRecord (Con.squeezeOf (Con.schedule H x).k))=Con.sortLabel ∘ Prod.fst := by
    funext p; rfl
  rw [this,←List.map_map,List.map_fst_zip (by omega),hfl]
  exact List.Perm.refl _

theorem refList_length (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) : (refList o).length=901+Interface.srcN x := by
  obtain ⟨o',hr',_,hn,_⟩ := Con.reference_spec H x src hx
  have e : o'=o := Option.some.inj (hr'.symm.trans hr)
  subst e
  simp only [refList,List.length_map,List.length_range]
  delta Con.vertexCount
  omega

/-- **Theorem V reduced to (G), (B), (K)** (for every `H`): (D) and (C) are now theorems. -/
theorem theoremV_of_gaps (H : Interface.W → Nat)
    (hrows : ∀ x src o, BinarySource.parse x=some src → Con.reference H x=some o →
      ∃ δ B : Rat,
        (∀ f, f∈(Con.physicalBody H x).faces.map Prod.fst →
          f.a<f.b ∧ f.b<f.c ∧ f.c<(refList o).length ∧ GapTri (refList o) f.a f.b f.c δ) ∧
        (∀ v, v<Con.vertexCount o → VBounded (scaleZ (squeezeAt H x) (Con.refPoint o v)) B) ∧
        errAt H x o≤B ∧ 336*errAt H x o*B*B<squeezeAt H x*δ) :
    Interface.TheoremVSpec (Con.bodyData H) := by
  apply theoremV_of_rows H distinct_faces
  intro x src o hx hr
  obtain ⟨δ,B,hg,hb,he,hk⟩ := hrows x src o hx hr
  refine ⟨δ,B,hg,?_,hb,he,hk⟩
  intro a ha
  rw [refList_length H x src hx o hr] at ha
  exact link_cycles _ (srcN_pos x src hx) _ (faces_perm H x src hx) a ha

end ConvexUnfolding.SectionI.Val
