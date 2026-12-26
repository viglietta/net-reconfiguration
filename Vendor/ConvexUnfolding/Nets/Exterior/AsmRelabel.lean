module

public import ConvexUnfolding.Nets.Exterior.X2Program

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The assembly data of X2 is a fixed function of the mask, relabelled by `N`

* `ufTreeParts_relabel`: Python `tree_parts` commutes with relabelling the faces by a strictly
  increasing map (generic).
* `asmData_local`: for every `N ≥ 1`, `asmData N e` is obtained from the `N`-free local data
  `asmLocal e` (union-find on the 1800 fixed faces numbered `0..1799`, local boundary checks)
  by relabelling with `phi N` (`0 ↦ 0`, `1 ↦ 1`, `2 ↦ 2N`, `3+q ↦ 2N+1+q`) and then mapping
  each fixed face to its actual index `actIdx N (phi N i)`.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionG.LabelGluing (portFace)

/-! ### Relabelling `tree_parts` -/

section Relabel
variable (φ : Nat → Nat) (hmono : ∀ a b, a<b → φ a<φ b)

include hmono in
theorem phi_inj {a b : Nat} (h : φ a=φ b) : a=b := by
  rcases Nat.lt_trichotomy a b with h1|h1|h1
  · exact absurd h (Nat.ne_of_lt (hmono _ _ h1))
  · exact h1
  · exact absurd h.symm (Nat.ne_of_lt (hmono _ _ h1))

include hmono in
theorem phi_lt_iff {a b : Nat} : φ a<φ b ↔ a<b := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy a b with h1|h1|h1
    · exact h1
    · subst h1; exact absurd h (Nat.lt_irrefl _)
    · exact absurd (hmono _ _ h1) (Nat.lt_asymm h)
  · exact hmono a b

/-- The relation between a local and a relabelled union-find state. -/
def RelR (n n' : Nat) (rep rep' : List Nat) : Prop :=
  rep.length=n ∧ rep'.length=n' ∧ (∀ u, u<n → ufFind rep u<n) ∧
  (∀ u, u<n → ufFind rep' (φ u)=φ (ufFind rep u)) ∧
  (∀ v, v<n' → (∀ u, u<n → φ u≠v) → ufFind rep' v=v)

theorem ufFind_of_ge (rep : List Nat) (v : Nat) (h : rep.length≤v) : ufFind rep v=v := by
  unfold ufFind; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem relR_init (n n' : Nat) (hφ : ∀ i, i<n → φ i<n') : RelR φ n n' (List.range n) (List.range n') := by
  refine ⟨by simp, by simp, fun u hu => by rw [ufFind_range n u hu]; exact hu, fun u hu => ?_, fun v hv _ => ufFind_range n' v hv⟩
  rw [ufFind_range n u hu, ufFind_range n' _ (hφ u hu)]

include hmono in
theorem relR_join (n n' : Nat) (hφ : ∀ i, i<n → φ i<n') (rep rep' : List Nat) (h : RelR φ n n' rep rep')
    (p : Nat × Nat) (hp1 : p.1<n) (hp2 : p.2<n) :
    (ufJoin rep' (φ p.1, φ p.2)).isSome=(ufJoin rep p).isSome ∧
    ∀ r r', ufJoin rep p=some r → ufJoin rep' (φ p.1, φ p.2)=some r' → RelR φ n n' r r' := by
  obtain ⟨hl, hl', hlt, hcom, hfix⟩ := h
  have e1 := hcom p.1 hp1
  have e2 := hcom p.2 hp2
  have hiff : ufFind rep' (φ p.1)=ufFind rep' (φ p.2) ↔ ufFind rep p.1=ufFind rep p.2 := by
    rw [e1, e2]; exact ⟨fun h => phi_inj φ hmono h, fun h => h ▸ rfl⟩
  unfold ufJoin
  simp only
  by_cases hc : ufFind rep p.1=ufFind rep p.2
  · rw [iteT hc, iteT (hiff.mpr hc)]; simp
  · rw [iteF hc, iteF (fun h => hc (hiff.mp h))]
    refine ⟨rfl, fun r r' hr hr' => ?_⟩
    simp only [Option.some.injEq] at hr hr'
    subst hr hr'
    refine ⟨by simp [hl], by simp [hl'], fun u hu => ?_, fun u hu => ?_, fun v hv hnot => ?_⟩
    · rw [ufFind_map _ _ u (by omega)]
      split
      · exact hlt _ hp2
      · exact hlt u hu
    · rw [ufFind_map _ _ u (by omega), ufFind_map _ _ (φ u) (by have := hφ u hu; omega), hcom u hu, e1, e2]
      by_cases hu' : ufFind rep u=ufFind rep p.1
      · rw [iteT hu', iteT (by rw [hu'])]
      · rw [iteF hu', iteF (fun h => hu' (phi_inj φ hmono h))]
    · rw [ufFind_map _ _ v (by omega), hfix v hv hnot, e1]
      rw [iteF (fun h => hnot _ (hlt _ hp1) h.symm)]

include hmono in
theorem ufRun_relabel (n n' : Nat) (hφ : ∀ i, i<n → φ i<n') : ∀ (es : List (Nat × Nat)) (rep rep' : List Nat),
    (∀ p, p∈es → p.1<n ∧ p.2<n) → RelR φ n n' rep rep' →
    (match ufRun rep es, ufRun rep' (es.map (fun p => (φ p.1, φ p.2))) with
     | none, none => True
     | some r, some r' => RelR φ n n' r r'
     | _, _ => False)
  | [], rep, rep', _, h => by simp [ufRun]; exact h
  | p::ps, rep, rep', hes, h => by
    have hp := hes p (by simp)
    obtain ⟨hs, hrel⟩ := relR_join φ hmono n n' hφ rep rep' h p hp.1 hp.2
    simp only [List.map_cons]
    cases hj : ufJoin rep p with
    | none =>
      rw [hj] at hs
      cases hj' : ufJoin rep' (φ p.1, φ p.2) with
      | none => rw [ufRun_none ps hj, ufRun_none _ hj']; trivial
      | some r' => rw [hj'] at hs; simp at hs
    | some r =>
      rw [hj] at hs
      cases hj' : ufJoin rep' (φ p.1, φ p.2) with
      | none => rw [hj'] at hs; simp at hs
      | some r' =>
        rw [ufRun_some ps hj, ufRun_some _ hj']
        exact ufRun_relabel n n' hφ ps r r' (fun q hq => hes q (by simp [hq])) (hrel r r' hj hj')

include hmono in
theorem groups_relabel (n n' : Nat) (Vl : List Nat) (hV : ∀ v, v∈Vl → v<n) (rep rep' : List Nat)
    (h : RelR φ n n' rep rep') : ufGroups (Vl.map φ) rep'=(ufGroups Vl rep).map (List.map φ) := by
  obtain ⟨_, _, _, hcom, _⟩ := h
  have hc : ∀ u v, u∈Vl → v∈Vl → (ufFind rep' (φ u)=ufFind rep' (φ v) ↔ ufFind rep u=ufFind rep v) := by
    intro u v hu hv
    rw [hcom u (hV u hu), hcom v (hV v hv)]
    exact ⟨fun h => phi_inj φ hmono h, fun h => h ▸ rfl⟩
  have hmin : minima (ufFind rep') (Vl.map φ)=(minima (ufFind rep) Vl).map φ := by
    unfold minima
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro f hf
    simp only [Function.comp]
    apply Bool.eq_iff_iff.mpr
    rw [isMin_iff, isMin_iff]
    constructor
    · intro H g hg hlt he
      exact H (φ g) (List.mem_map_of_mem hg) (hmono _ _ hlt) ((hc g f hg hf).mpr he)
    · intro H g hg hlt he
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
      exact H g0 hg0 ((phi_lt_iff φ hmono).mp hlt) ((hc g0 f hg0 hf).mp he)
  unfold ufGroups
  rw [hmin, List.map_map, List.map_map]
  apply List.map_congr_left
  intro m hm
  have hmV : m∈Vl := (List.mem_filter.mp hm).1
  simp only [Function.comp]
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro g hg
  simp only [Function.comp]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact hc g m hg hmV

include hmono in
/-- **`tree_parts` commutes with a strictly increasing relabelling.** -/
theorem ufTreeParts_relabel (n n' : Nat) (hφ : ∀ i, i<n → φ i<n') (Vl : List Nat) (hV : ∀ v, v∈Vl → v<n)
    (es : List (Nat × Nat)) (hes : ∀ p, p∈es → p.1<n ∧ p.2<n) :
    ufTreeParts n' (Vl.map φ) (es.map (fun p => (φ p.1, φ p.2)))=
      (ufTreeParts n Vl es).map (fun parts => parts.map (List.map φ)) := by
  have h := ufRun_relabel φ hmono n n' hφ es _ _ hes (relR_init φ n n' hφ)
  unfold ufTreeParts
  revert h
  cases ufRun (List.range n) es <;> cases ufRun (List.range n') (es.map (fun p => (φ p.1, φ p.2))) <;>
    intro h <;> simp at h ⊢
  exact groups_relabel φ hmono n n' Vl hV _ _ h

include hmono in
theorem partIdx_relabel (parts : List (List Nat)) (i : Nat) :
    partIdx (parts.map (List.map φ)) (φ i)=partIdx parts i := by
  unfold partIdx
  rw [List.findIdx_map]
  apply findIdx_congr'
  intro part _
  simp only [Function.comp]
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨a, ha, he⟩ => phi_inj φ hmono he ▸ ha, fun h => ⟨i, h, rfl⟩⟩

end Relabel

/-! ### The relabelling of the fixed faces -/

/-- Local fixed face `i < 1800` to its face of `fullFaces N`. -/
def phiN (N i : Nat) : Nat := if i=0 then 0 else if i=1 then 1 else if i=2 then 2*N else 2*N+i-2

theorem phiN_mono (N : Nat) (hN : 1≤N) : ∀ a b, a<b → phiN N a<phiN N b := by
  intro a b h; unfold phiN; split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem phiN_lt (N : Nat) : ∀ i, i<1800 → phiN N i<nFaces N := by
  intro i h; unfold phiN nFaces; split <;> (try split) <;> (try split) <;> omega

theorem sorted_eq_of_mem : ∀ (l m : List Nat), l.Pairwise (·<·) → m.Pairwise (·<·) → (∀ x, x∈l ↔ x∈m) → l=m
  | [], [], _, _, _ => rfl
  | [], y::_, _, _, h => absurd ((h y).mpr (by simp)) (by simp)
  | x::_, [], _, _, h => absurd ((h x).mp (by simp)) (by simp)
  | x::l, y::m, hl, hm, h => by
    rw [List.pairwise_cons] at hl hm
    have hxy : x=y := by
      have hx := (h x).mp (by simp)
      have hy := (h y).mpr (by simp)
      rcases List.mem_cons.mp hx with e|e
      · exact e
      rcases List.mem_cons.mp hy with e'|e'
      · exact e'.symm
      have := hm.1 x e; have := hl.1 y e'; omega
    subst hxy
    rw [sorted_eq_of_mem l m hl.2 hm.2 (fun z => by
      constructor
      · intro hz
        have hzm := (h z).mp (by simp [hz])
        rcases List.mem_cons.mp hzm with e|e
        · have := hl.1 z hz; omega
        · exact e
      · intro hz
        have hzl := (h z).mpr (by simp [hz])
        rcases List.mem_cons.mp hzl with e|e
        · have := hm.1 z hz; omega
        · exact e)]

theorem pairwise_map_mono (φ : Nat → Nat) (hmono : ∀ a b, a<b → φ a<φ b) :
    ∀ l : List Nat, l.Pairwise (·<·) → (l.map φ).Pairwise (·<·) := by
  intro l h; rw [List.pairwise_map]; exact h.imp (fun {a b} hab => hmono a b hab)

theorem range_sorted (n : Nat) : (List.range n).Pairwise (·<·) := by
  rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp; exact hij

theorem fixedL_eq (N : Nat) (hN : 1≤N) : fixedL N=(List.range 1800).map (phiN N) := by
  apply sorted_eq_of_mem
  · exact (range_sorted _).filter _
  · exact pairwise_map_mono _ (phiN_mono N hN) _ (range_sorted _)
  · intro z
    simp only [fixedL, List.mem_filter, List.mem_range, List.mem_map, nFaces, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hz, ((h|h)|h)|h⟩
      · exact ⟨0, by omega, by simp [phiN, h]⟩
      · exact ⟨1, by omega, by simp [phiN, h]⟩
      · exact ⟨2, by omega, by simp [phiN, h]⟩
      · exact ⟨z-2*N+2, by omega, by unfold phiN; split <;> (try split) <;> (try split) <;> omega⟩
    · rintro ⟨i, hi, rfl⟩
      unfold phiN
      split
      · omega
      · split
        · omega
        · split <;> omega

/-! ### The always-retained hinge `(2, 285)` -/

theorem hasEdge_2_285 (f : Tri) (h1 : f.1≠285) (h2 : f.2.1≠285) (h3 : f.2.2≠285) : hasEdge f (2,285)=false := by
  obtain ⟨a, b, c⟩ := f
  simp only at h1 h2 h3
  simp only [hasEdge, edgeOf, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]
  omega

theorem incidFrom_none (e : Nat × Nat) : ∀ (k : Nat) (fs : List Tri), (∀ f, f∈fs → hasEdge f e=false) →
    incidFrom e k fs=[]
  | _, [], _ => rfl
  | k, f::fs, h => by
    simp only [incidFrom]
    rw [iteF (by rw [h f (by simp)]; decide)]
    exact incidFrom_none e (k+1) fs (fun g hg => h g (by simp [hg]))

theorem labels_no_2 : ∀ (n p q : Nat), 285≤p → 285≤q →
    ∀ f, f∈SectionD.SourceRows.labels p q n → hasEdge f (2,285)=false ∨ (f.1≠2 ∧ f.2.1≠2 ∧ f.2.2≠2)
  | 0, p, q, hp, _, f, hf => by
    simp only [SectionD.SourceRows.labels, List.mem_singleton] at hf; subst hf; right; simp; omega
  | n+1, p, q, hp, hq, f, hf => by
    simp only [SectionD.SourceRows.labels, List.mem_cons] at hf
    rcases hf with rfl|rfl|hf
    · right; simp; omega
    · right; simp; omega
    · exact labels_no_2 n q (q+1) hq (by omega) f hf

theorem hasEdge_no2 (f : Tri) (h : f.1≠2 ∧ f.2.1≠2 ∧ f.2.2≠2) : hasEdge f (2,285)=false := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  simp only [hasEdge, edgeOf, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]
  omega

theorem hinge20_eq (N : Nat) (hN : 1≤N) : hinge20 N=(0,1) := by
  obtain ⟨M, rfl⟩ : ∃ M, N=M+1 := ⟨N-1, by omega⟩
  have hsrc : incid (srcFaces (M+1)) (2,285)=[0,1] := by
    unfold incid srcFaces
    simp only [SectionD.SourceRows.labels, incidFrom]
    rw [iteT (by decide), iteT (by decide), incidFrom_none _ _ _ (fun f hf => by
      rcases labels_no_2 M 285 286 (by decide) (by decide) f hf with h|h
      · exact h
      · exact hasEdge_no2 f h)]
  have hext : incidFrom (2,285) ((srcFaces (M+1)).length) (extFaces (M+1))=[] := by
    apply incidFrom_none
    intro f hf
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf
    apply hasEdge_2_285 <;> simp only [ConvexUnfolding.SectionC.HistoryPlan.mapLabels, sh,
      ConvexUnfolding.SectionC.FixedGuardConstruction.sourceShift] <;>
      split <;> omega
  unfold hinge20
  rw [show incid (fullFaces (M+1)) (2,285)=[0,1] by
    unfold incid fullFaces; rw [incidFrom_append]; unfold incid at hsrc; rw [hsrc, Nat.zero_add, hext]; rfl]
  rfl

/-! ### The local data -/

/-- Python `retained` hinge of the exterior label `x`, in local fixed-face numbering. -/
def localEnds (x : Nat) : Nat × Nat :=
  if isPortB (E0 x) then
    (if E0 x=(0,1) then 2 else if E0 x=(1,2) then 1 else 0, (I0 x).1+3)
  else ((I0 x).1+3, (I0 x).2+3)

def localPairs (e : List Bool) : List (Nat × Nat) :=
  ((List.range 2697).filter (fun x => bit e x)).map localEnds++[(0,1)]

/-- `N`-free part of `asmData`: Python `tree_parts` on the 1800 fixed faces and the boundary
checks (`0`, `1`, `2` are the restored source faces, `(I0 0).1+3` the port face of `(0,1)`). -/
def asmLocal (e : List Bool) : Option (List (List Nat)) :=
  match ufTreeParts 1800 (List.range 1800) (localPairs e) with
  | none => none
  | some parts =>
    if parts.length==2 && partIdx parts 0==partIdx parts 1 && partIdx parts 2==partIdx parts ((I0 0).1+3) &&
      partIdx parts 0!=partIdx parts 2 then some parts else none

theorem localEnds_lt (x : Nat) (hx : x<2697) : (localEnds x).1<1800 ∧ (localEnds x).2<1800 := by
  obtain ⟨h1, _, hr⟩ := inc_spec x hx
  unfold localEnds
  split
  · constructor
    · split <;> (try split) <;> omega
    · simp only; omega
  · next hnp =>
    rcases hr with ⟨h, _⟩|⟨_, _, h2, _⟩
    · exact absurd h hnp
    · simp only; omega

theorem localPairs_lt (e : List Bool) : ∀ p, p∈localPairs e → p.1<1800 ∧ p.2<1800 := by
  intro p hp
  simp only [localPairs, List.mem_append, List.mem_map, List.mem_filter, List.mem_range, List.mem_singleton] at hp
  rcases hp with ⟨x, ⟨hx, _⟩, rfl⟩|rfl
  · exact localEnds_lt x hx
  · decide

theorem phiN_add3 (N q : Nat) : phiN N (q+3)=q+(2*N+1) := by
  unfold phiN; split <;> (try split) <;> (try split) <;> omega

theorem port_local (N c : Nat) (hc : c<3) :
    portFace N c=phiN N (if portEdge c=(0,1) then 2 else if portEdge c=(1,2) then 1 else 0) := by
  have hc' : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases hc' with rfl|rfl|rfl
  · rw [show portEdge 0=(0,1) from rfl, iteT rfl]; simp [portFace, phiN]
  · rw [show portEdge 1=(1,2) from rfl, iteF (by decide), iteT rfl]; simp [portFace, phiN]
  · rw [show portEdge 2=(0,2) from rfl, iteF (by decide), iteF (by decide)]; simp [portFace, phiN]

theorem extEnds_local (N : Nat) (hN : 1≤N) (x : Nat) (hx : x<2697) :
    extEnds N x=(phiN N (localEnds x).1, phiN N (localEnds x).2) := by
  obtain ⟨h1, _, hr⟩ := inc_spec x hx
  unfold localEnds
  cases hp : isPortB (E0 x)
  · rw [extEnds_nonport N x hx hp]
    simp only [Bool.false_eq_true, ite_false, phiN]
    congr 1 <;> (split <;> (try split) <;> (try split) <;> omega)
  · simp only [ite_true]
    have hc : ∃ c, c<3 ∧ x=portIdx c ∧ E0 x=portEdge c := by
      rw [isPortB_iff] at hp
      rcases hp with h|h|h
      · exact ⟨0, by decide, E0_inj hx (E0_port 0 (by decide)).2 (h.trans (E0_port 0 (by decide)).1.symm), h⟩
      · exact ⟨1, by decide, E0_inj hx (E0_port 1 (by decide)).2 (h.trans (E0_port 1 (by decide)).1.symm), h⟩
      · exact ⟨2, by decide, E0_inj hx (E0_port 2 (by decide)).2 (h.trans (E0_port 2 (by decide)).1.symm), h⟩
    obtain ⟨c, hc, hxc, he⟩ := hc
    have hport := extEnds_port N c hN hc
    rw [port_eq N c hc, ← hxc] at hport
    rw [hport, he, phiN_add3, ← port_local N c hc]

theorem phiN_zero (N : Nat) : phiN N 0=0 := by simp [phiN]
theorem phiN_one (N : Nat) : phiN N 1=1 := by simp [phiN]
theorem phiN_two (N : Nat) : phiN N 2=2*N := by simp [phiN]

theorem retainedPairs_local (N : Nat) (hN : 1≤N) (e : List Bool) :
    retainedPairs N e=(localPairs e).map (fun p => (phiN N p.1, phiN N p.2)) := by
  have key : ∀ i, i<1800 → ((List.range 1800).map (phiN N)).contains (phiN N i)=true := by
    intro i hi; simp only [List.contains_iff_mem, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩
  have hmap : ((List.range 2697).filter (fun x => bit e x)).map (extEnds N)=
      (((List.range 2697).filter (fun x => bit e x)).map localEnds).map (fun p => (phiN N p.1, phiN N p.2)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    exact extEnds_local N hN x (List.mem_range.mp (List.mem_filter.mp hx).1)
  have hfilt : (((List.range 2697).filter (fun x => bit e x)).map (extEnds N)++[hinge20 N]).filter
      (fun p => (fixedL N).contains p.1 && (fixedL N).contains p.2)=
      ((List.range 2697).filter (fun x => bit e x)).map (extEnds N)++[hinge20 N] := by
    apply List.filter_eq_self.mpr
    intro p hp
    rw [fixedL_eq N hN]
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range, List.mem_singleton] at hp
    rcases hp with ⟨x, ⟨hx, _⟩, rfl⟩|rfl
    · rw [extEnds_local N hN x hx]
      simp only [key _ (localEnds_lt x hx).1, key _ (localEnds_lt x hx).2, Bool.and_self]
    · rw [hinge20_eq N hN]
      have h0 := key 0 (by decide)
      have h1 := key 1 (by decide)
      rw [phiN_zero] at h0
      rw [phiN_one] at h1
      simp only [h0, h1, Bool.and_self]
  unfold retainedPairs localPairs
  rw [hfilt, hmap, List.map_append, hinge20_eq N hN]
  simp only [List.map_cons, List.map_nil, phiN_zero, phiN_one]

/-- **`asmData` from the local data**, for every `N ≥ 1`. -/
theorem asmData_local (N : Nat) (hN : 1≤N) (e : List Bool) :
    asmData N e=(asmLocal e).map (fun parts => parts.map (fun part =>
      ((part.map (fun i => actIdx N (phiN N i))).mergeSort (fun a b => decide (a≤b)),
       (localPairs e).map (fun q => (actIdx N (phiN N q.1), actIdx N (phiN N q.2)))))) := by
  have hmono := phiN_mono N hN
  unfold asmData asmLocal
  simp only
  rw [retainedPairs_local N hN, fixedL_eq N hN,
    ufTreeParts_relabel (phiN N) hmono 1800 (nFaces N) (phiN_lt N) (List.range 1800)
      (fun v hv => List.mem_range.mp hv) (localPairs e) (localPairs_lt e)]
  cases ufTreeParts 1800 (List.range 1800) (localPairs e) with
  | none => rfl
  | some parts =>
    simp only [Option.map_some]
    have h0 := partIdx_relabel (phiN N) hmono parts 0
    have h1 := partIdx_relabel (phiN N) hmono parts 1
    have h2 := partIdx_relabel (phiN N) hmono parts 2
    have h3 := partIdx_relabel (phiN N) hmono parts ((I0 0).1+3)
    rw [phiN_zero] at h0
    rw [phiN_one] at h1
    rw [phiN_two] at h2
    have e3 : portOuter N 0=phiN N ((I0 0).1+3) := by
      unfold portOuter
      rw [extEnds_port N 0 hN (by decide), phiN_add3]
      rfl
    rw [e3, h0, h1, h2, h3, List.length_map]
    by_cases hc : (parts.length==2 && partIdx parts 0==partIdx parts 1 &&
        partIdx parts 2==partIdx parts ((I0 0).1+3) && partIdx parts 0!=partIdx parts 2)=true
    · rw [iteT hc, iteT hc]
      simp only [Option.map_some, List.map_map]
      apply congrArg some
      apply List.map_congr_left
      intro part _
      simp only [Function.comp, viewFaces, List.map_map]
      rfl
    · rw [iteF hc, iteF hc]; rfl

end ConvexUnfolding.SectionI.Ext
