module

public import ConvexUnfolding.Nets.Exterior.PyBlueprintData
public import ConvexUnfolding.Nets.Exterior.ExtAcceptance

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `decode` equals a literal transcription of Python `ExteriorBlueprint.decode`

Python's hinge filter `len(ff) == 2 and both in vertices`
is `pySel` on the certificate incidences `I0`.

Proved: **`decode_eq_decodePy : 1 ≤ N → decode N e = decodePy e`** (every `e`).
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.ExteriorTest.DecodePython

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionC ConvexUnfolding.SectionG
open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.LabelStable
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionI.ExteriorTest.PyBlueprintData
open ConvexUnfolding.SectionI.Ext (bitEdge_eq decode_indep filterMap_congr' lowerRim_eq)

/-- Python: selected hinges with two faces, both in `vertices` (local face indices). -/
def pySel (e : List Bool) (Vl : List Nat) : List (Nat × Nat) :=
  (List.range 2697).filterMap (fun x =>
    if bit e x && !isPortB (E0 x) && Vl.contains (I0 x).1 && Vl.contains (I0 x).2 then some (I0 x) else none)

def pyUpper : List Nat := List.range 561
def pyLower : List Nat := (List.range 1236).map (·+561)
def pyAll : List Nat := List.range 1797

/-- **Python `ExteriorBlueprint.decode(mask) is not None`**, transcribed. -/
def decodePy (e : List Bool) : Bool :=
  (e.length==2697) &&
  pyRequired.all (fun d => bit e (extEdgesLit.idxOf d)) &&
  pyBaselines.all (fun b => !(b.1==0 || b.1==1) || !bit e (extEdgesLit.idxOf (edgeOf b.1 b.2))) &&
  pyGuardFaces.all (fun ff => (ufTreeParts 1797 ff (pySel e ff)).map List.length==some 2) &&
  pyBaselineFaces.all (fun ff => (ufTreeParts 1797 ff (pySel e ff)).map List.length==some 1) &&
  (match ufTreeParts 1797 pyUpper (pySel e pyUpper), ufTreeParts 1797 pyLower (pySel e pyLower) with
   | some up, some low =>
     up.length==3 && low.length==6 && decide ((pyPortFaces.map (partIdx up)).Nodup) &&
     (List.range low.length).all (fun i => (pyRimLower.filter (fun f => partIdx low f==i)).length==1)
   | _, _ => false) &&
  ((ufTreeParts 1797 pyAll (pySel e pyAll)).map List.length==some 3) &&
  (e.count true==1797)

/-! ### Edge selection -/

theorem isPortIdx_one (x : Nat) (hx : x<2697) : isPortIdx 1 x=isPortB (E0 x) := by
  cases h : isPortIdx 1 x
  · exact (nonport_of_ne 1 x hx (isPortIdx_false 1 h)).symm
  · unfold isPortIdx at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    have hc : ∃ c, c<3 ∧ x=port 1 c := by
      rcases h with (h|h)|h
      · exact ⟨0, by decide, h⟩
      · exact ⟨1, by decide, h⟩
      · exact ⟨2, by decide, h⟩
    obtain ⟨c, hc, rfl⟩ := hc
    rw [port_eq 1 c hc, (E0_port c hc).1]
    unfold portEdge; split <;> (try split) <;> rfl

theorem pySel_eq (e : List Bool) (V : Nat → Bool) (_hV : ∀ q, V q=true → q<1797) :
    pySel e ((List.range 1797).filter V)=selEdges 1 e V := by
  unfold pySel selEdges
  apply filterMap_congr'
  intro x hx
  have hx' := List.mem_range.mp hx
  rw [isPortIdx_one x hx']
  cases hp : isPortB (E0 x)
  · rw [locEnds_nonport 1 x hx' hp]
    obtain ⟨_, _, hr⟩ := inc_spec x hx'
    have hlt : (I0 x).1<1797 ∧ (I0 x).2<1797 := by
      rcases hr with ⟨h, _⟩|⟨_, h12, h2, _⟩
      · rw [hp] at h; exact absurd h (by decide)
      · omega
    have hc : ∀ q, q<1797 → ((List.range 1797).filter V).contains q=V q := by
      intro q hq
      cases hq' : V q <;> simp [List.mem_filter, hq, hq']
    rw [hc _ hlt.1, hc _ hlt.2]
  · simp

theorem filter_upper : (List.range 1797).filter upperV=pyUpper := by decide +kernel
theorem filter_lower : (List.range 1797).filter lowerV=pyLower := by decide +kernel
theorem filter_all : (List.range 1797).filter allV=pyAll := by decide +kernel

theorem upperV_lt : ∀ q, upperV q=true → q<1797 := by intro q h; simp [upperV] at h; omega
theorem lowerV_lt : ∀ q, lowerV q=true → q<1797 := by intro q h; simp [lowerV] at h; omega
theorem allV_lt : ∀ q, allV q=true → q<1797 := by intro q h; simpa [allV] using h
theorem inGuard_lt (g : FixedGuardData.GuardSpec) : ∀ q, inGuard g q=true → q<1797 := by
  intro q h; simp only [inGuard, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1
theorem inBaseline_lt (b : Nat × Nat) : ∀ q, inBaseline b q=true → q<1797 := by
  intro q h; simp only [inBaseline, Bool.and_eq_true, decide_eq_true_eq] at h; omega

/-- A `treeParts` call of `decode` as the Python call on the Python vertex list. -/
theorem tp_py (e : List Bool) (V : Nat → Bool) (hV : ∀ q, V q=true → q<1797) :
    treeParts 1797 V (selEdges 1 e V)=
      (ufTreeParts 1797 ((List.range 1797).filter V) (pySel e ((List.range 1797).filter V))).map List.length := by
  rw [pySel_eq e V hV]; exact treeParts_selEdges 1 e V hV

/-! ### Generic list facts -/

theorem all_congr_mem {α : Type} (l l' : List α) (p : α → Bool) (h : ∀ a, a∈l ↔ a∈l') : l.all p=l'.all p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun H a ha => H a ((h a).mpr ha), fun H a ha => H a ((h a).mp ha)⟩

theorem all_range_getElem {α : Type} (l : List α) (F : Nat → Bool) (G : α → Bool)
    (h : ∀ i (hi : i<l.length), F i=G l[i]) : (List.range l.length).all F=l.all G := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro H a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [← h i hi]; exact H i hi
  · intro H i hi
    rw [h i hi]; exact H _ (List.getElem_mem hi)

theorem nodup3 (a b c : Nat) : [a,b,c].Nodup ↔ a≠b ∧ a≠c ∧ b≠c := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or,
    not_false_eq_true]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-! ### Fixed data used by D5/D6 -/

theorem poFace_py (c : Nat) (hc : c<3) : poFace 1 c=pyPortFaces.getD c 0 := by
  rw [poFace_eq 1 (by decide) c hc, ← ports_py]
  have hc' : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases hc' with rfl|rfl|rfl <;> rfl

theorem rims_small : (List.range 6).all (fun a => decide (extEdgesLit.idxOf (rimEdge a)<2697) && !isPortB (rimEdge a))=true := by
  decide +kernel

theorem lowerRim_one (a : Nat) (ha : a<6) : lowerRim 1 a=(I0 (extEdgesLit.idxOf (rimEdge a))).2 := by
  unfold lowerRim
  have hidx : rimIdx 1 a=extEdgesLit.idxOf (rimEdge a) := by
    unfold rimIdx extEdges
    rw [ConvexUnfolding.SectionI.Ext.idxOf_map_inj (shiftPair 1) (fun _ _ h => shiftPair_eq.mp h)]
  have hr : extEdgesLit.idxOf (rimEdge a)<2697 ∧ isPortB (rimEdge a)=false := by
    have h := List.all_eq_true.mp rims_small a (List.mem_range.mpr ha)
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    exact h
  have hE : E0 (extEdgesLit.idxOf (rimEdge a))=rimEdge a := by
    rw [E0_eq]; rw [getD_lt _ (by have := lengths_ok.1; omega)]; exact List.getElem_idxOf _
  rw [hidx, locEnds_nonport 1 _ hr.1 (by rw [hE]; exact hr.2)]

theorem rimLower_data : (List.range 6).map (fun a => (I0 (extEdgesLit.idxOf (rimEdge a))).2)=pyRimLower := by
  decide +kernel

theorem rimLower_map : (List.range 6).map (lowerRim 1)=pyRimLower := by
  rw [← rimLower_data]
  apply List.map_congr_left
  intro a ha
  exact lowerRim_one a (List.mem_range.mp ha)

theorem pyRimLower_lower : ∀ f, f∈pyRimLower → f∈pyLower := by decide +kernel
theorem pyPortFaces_upper : ∀ f, f∈pyPortFaces → f∈pyUpper := by decide +kernel

/-! ### D5 and D6 -/

theorem ufTreeParts_some {n : Nat} {Vl : List Nat} {es : List (Nat × Nat)} {parts : List (List Nat)}
    (h : ufTreeParts n Vl es=some parts) : ∃ rep, ufRun (List.range n) es=some rep ∧ parts=ufGroups Vl rep := by
  unfold ufTreeParts at h
  cases hr : ufRun (List.range n) es with
  | none => rw [hr] at h; simp at h
  | some rep => rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; exact ⟨rep, rfl, h.symm⟩

theorem sel_lt (e : List Bool) (V : Nat → Bool) (hV : ∀ q, V q=true → q<1797) :
    ∀ p, p∈selEdges 1 e V → p.1<1797 ∧ p.2<1797 := by
  intro p hp
  obtain ⟨_, _, _, _, h1, h2, rfl⟩ := (mem_selEdges 1 e V p).mp hp
  exact ⟨hV _ h1, hV _ h2⟩

theorem sel_in (e : List Bool) (V : Nat → Bool) (hV : ∀ q, V q=true → q<1797) :
    ∀ p, p∈selEdges 1 e V → p.1<1797 ∧ p.2<1797 ∧ V p.1=true ∧ V p.2=true := by
  intro p hp
  obtain ⟨_, _, _, _, h1, h2, rfl⟩ := (mem_selEdges 1 e V p).mp hp
  exact ⟨hV _ h1, hV _ h2, h1, h2⟩

/-- The port test of D5. -/
theorem d5_ports (e : List Bool) (rep : List Nat)
    (hr : ufRun (List.range 1797) (selEdges 1 e upperV)=some rep) :
    (let lu := labels 1797 (selEdges 1 e upperV)
     labAt lu (poFace 1 0)!=labAt lu (poFace 1 1) && labAt lu (poFace 1 0)!=labAt lu (poFace 1 2) &&
       labAt lu (poFace 1 1)!=labAt lu (poFace 1 2))=
      decide ((pyPortFaces.map (partIdx (ufGroups pyUpper rep))).Nodup) := by
  simp only
  rw [poFace_py 0 (by decide), poFace_py 1 (by decide), poFace_py 2 (by decide)]
  have hmem := pyPortFaces_upper
  have hlab : ∀ f g, f∈pyPortFaces → g∈pyPortFaces →
      (partIdx (ufGroups pyUpper rep) f=partIdx (ufGroups pyUpper rep) g ↔
        labAt (labels 1797 (selEdges 1 e upperV)) f=labAt (labels 1797 (selEdges 1 e upperV)) g) := by
    intro f g hf hg
    have hf' := hmem f hf
    have hg' := hmem g hg
    rw [partIdx_eq_iff pyUpper rep f g hf' hg']
    exact uf_some_label 1797 _ (sel_lt e upperV upperV_lt) rep hr f g
      (by simp [pyUpper] at hf'; omega) (by simp [pyUpper] at hg'; omega)
  have h01 := hlab 140 281 (by decide) (by decide)
  have h02 := hlab 140 286 (by decide) (by decide)
  have h12 := hlab 281 286 (by decide) (by decide)
  simp only [pyPortFaces, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at *
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, nodup3]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  rw [h01, h02, h12]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

/-- The rim test of D6. -/
theorem d6_rims (e : List Bool) (rep : List Nat)
    (hr : ufRun (List.range 1797) (selEdges 1 e lowerV)=some rep) :
    (let ll := labels 1797 (selEdges 1 e lowerV)
     (roots 1797 lowerV ll).all (fun r => ((List.range 6).filter (fun a => labAt ll (lowerRim 1 a)==r)).length==1))=
      (List.range (ufGroups pyLower rep).length).all (fun i =>
        (pyRimLower.filter (fun f => partIdx (ufGroups pyLower rep) f==i)).length==1) := by
  simp only
  have hes := sel_in e lowerV lowerV_lt
  have hlt := sel_lt e lowerV lowerV_lt
  have hroots : roots 1797 lowerV (labels 1797 (selEdges 1 e lowerV))=minima (ufFind rep) pyLower := by
    rw [roots_eq_minima 1797 lowerV _ hes, filter_lower]
    apply minima_congr
    intro u v hu hv
    have hu' : u<1797 := by simp [pyLower] at hu; omega
    have hv' : v<1797 := by simp [pyLower] at hv; omega
    exact (uf_some_label 1797 _ hlt rep hr u v hu' hv').symm
  have hnd : pyLower.Nodup := by rw [← filter_lower]; exact List.nodup_range.filter _
  rw [hroots]
  unfold ufGroups
  rw [List.length_map]
  symm
  apply all_range_getElem
  intro i hi
  have hmi : (minima (ufFind rep) pyLower)[i]∈roots 1797 lowerV (labels 1797 (selEdges 1 e lowerV)) := by
    rw [hroots]; exact List.getElem_mem hi
  have hmr := (mem_roots.mp hmi)
  have hrow : ∀ a, a∈List.range 6 → ((fun f => partIdx ((minima (ufFind rep) pyLower).map
      (fun f => pyLower.filter (fun g => ufFind rep g==ufFind rep f))) f==i) ∘ lowerRim 1) a=
      (labAt (labels 1797 (selEdges 1 e lowerV)) (lowerRim 1 a)==(minima (ufFind rep) pyLower)[i]) := by
    intro a ha
    have hf : lowerRim 1 a∈pyLower := pyRimLower_lower _ (by rw [← rimLower_map]; exact List.mem_map_of_mem ha)
    have hf' : lowerRim 1 a<1797 := by simp [pyLower] at hf; omega
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp, beq_iff_eq]
    have := partIdx_eq_idx pyLower rep hnd (lowerRim 1 a) hf i hi
    unfold ufGroups at this
    rw [this, uf_some_label 1797 _ hlt rep hr _ _ hf' hmr.1, hmr.2.2]
  rw [← rimLower_map, List.filter_map, List.length_map, List.filter_congr hrow]

/-! ### The equivalence -/

theorem decode_eq_decodePy (N : Nat) (hN : 1≤N) (e : List Bool) : decode N e=decodePy e := by
  rw [decode_indep N hN e]
  have hreq : ∀ d, d∈required0 ↔ d∈pyRequired := by
    have h := required_py
    intro d
    constructor
    · intro hd; have := List.all_eq_true.mp h.2.2 d hd; simpa using this
    · intro hd; have := List.all_eq_true.mp h.2.1 d hd; simpa using this
  have hD1 : required0.all (fun d => bitEdge 1 e d)=pyRequired.all (fun d => bit e (extEdgesLit.idxOf d)) := by
    simp only [bitEdge_eq]; exact all_congr_mem _ _ _ hreq
  have hD2 : baselineRows.all (fun b => !(b.1==0 || b.1==1) || !bitEdge 1 e (edgeOf b.1 b.2))=
      pyBaselines.all (fun b => !(b.1==0 || b.1==1) || !bit e (extEdgesLit.idxOf (edgeOf b.1 b.2))) := by
    simp only [bitEdge_eq, baseline_py.1]
  have hD3 : (FixedGuardData.guards).all (fun g => treeParts 1797 (inGuard g) (selEdges 1 e (inGuard g))==some 2)=
      pyGuardFaces.all (fun ff => (ufTreeParts 1797 ff (pySel e ff)).map List.length==some 2) := by
    rw [← guard_faces_py, List.all_map]
    apply List.all_congr rfl
    intro g
    simp only [Function.comp]
    rw [tp_py e (inGuard g) (inGuard_lt g)]
  have hD4 : baselineRows.all (fun b => treeParts 1797 (inBaseline b) (selEdges 1 e (inBaseline b))==some 1)=
      pyBaselineFaces.all (fun ff => (ufTreeParts 1797 ff (pySel e ff)).map List.length==some 1) := by
    rw [← baseline_faces_py, List.all_map]
    apply List.all_congr rfl
    intro b
    simp only [Function.comp]
    rw [tp_py e (inBaseline b) (inBaseline_lt b)]
  have hD7 : (treeParts 1797 allV (selEdges 1 e allV)==some 3)=
      ((ufTreeParts 1797 pyAll (pySel e pyAll)).map List.length==some 3) := by
    rw [tp_py e allV allV_lt, filter_all]
  have hU : treeParts 1797 upperV (selEdges 1 e upperV)=(ufTreeParts 1797 pyUpper (selEdges 1 e upperV)).map List.length := by
    rw [treeParts_selEdges 1 e upperV upperV_lt, filter_upper]
  have hL : treeParts 1797 lowerV (selEdges 1 e lowerV)=(ufTreeParts 1797 pyLower (selEdges 1 e lowerV)).map List.length := by
    rw [treeParts_selEdges 1 e lowerV lowerV_lt, filter_lower]
  have hpU : pySel e pyUpper=selEdges 1 e upperV := by rw [← filter_upper]; exact pySel_eq e upperV upperV_lt
  have hpL : pySel e pyLower=selEdges 1 e lowerV := by rw [← filter_lower]; exact pySel_eq e lowerV lowerV_lt
  unfold decode decodePy
  rw [hD1, hD2, hD3, hD4, hD7, hpU, hpL, hU, hL]
  cases hu : ufTreeParts 1797 pyUpper (selEdges 1 e upperV) with
  | none => simp
  | some up =>
    cases hl : ufTreeParts 1797 pyLower (selEdges 1 e lowerV) with
    | none => simp
    | some low =>
      obtain ⟨repU, hrU, hup⟩ := ufTreeParts_some hu
      obtain ⟨repL, hrL, hlow⟩ := ufTreeParts_some hl
      rw [hup, hlow, d5_ports e repU hrU, d6_rims e repL hrL]
      have hs : ∀ a b : Nat, (some a==some b)=(a==b) := by
        intro a b; cases h : a==b <;> simp_all
      simp only [Option.map_some, hs, Bool.and_assoc]
      rw [Bool.and_left_comm (decide (List.map (partIdx (ufGroups pyUpper repU)) pyPortFaces).Nodup)]

end ConvexUnfolding.SectionI.ExteriorTest.DecodePython
