module

public import ConvexUnfolding.Nets.PropW.LocalData

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Python `tree_parts` on the canonical local forest (kernel certificate)

Module `ConvexUnfolding.Nets.PropW.LocalCert`, namespace `ConvexUnfolding.SectionI.PropW.LocalComb`.

The fixed faces of X2 are input-independent up to the source shift: EXT's `asmData_local`
relabels `fixedL N`/`retainedPairs N e` to the 1800 local faces through the strictly increasing
`phiN N`. On the local side one kernel certificate (`certE`, `certR k`, `certC`: linear passes with
64-block lookups; data in `ConvexUnfolding.Nets.PropW.LocalData`) fixes Python `tree_parts` at the canonical mask `e0`:

* `localPairs_fast`, `localFast_eq`: EXT's `localPairs e0` is the literal `Ec.flatten`
  (`bit e0 x` read as `e0Mask.testBit x`, `E0`/`I0` as block lookups);
* `certE_true`, `certR0`–`certR5`, `certC_true`: the certificate passes (`decide +kernel`, in eight
  separate declarations to bound the kernel's memory);
* **`uf_local`**: `ufTreeParts 1800 (range 1800) (localPairs e0) = some partsLoc`, where the two parts
  `partR 0`, `partR 2` are the label classes of the roots `0` and `2` (sizes 1750 and 50).

Nothing geometric is proved here.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW.LocalComb

open ConvexUnfolding.SectionI.PropW.TreeCert
open ConvexUnfolding.SectionI.PropW.LocalData
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.CanB (e0 e0Mask)
open ConvexUnfolding.SectionI.Interface (W srcN srcN_of_parse)

/-! ### `localPairs e0` in fast form -/

def localEndsF (x : Nat) : Nat × Nat :=
  if isPortB (lk2 CE (0,0) x) then
    (if lk2 CE (0,0) x=(0,1) then 2 else if lk2 CE (0,0) x=(1,2) then 1 else 0, (lk2 CI (0,0) x).1+3)
  else ((lk2 CI (0,0) x).1+3, (lk2 CI (0,0) x).2+3)

def localFast : List (Nat × Nat) :=
  (List.range 2697).filterMap (fun x => if e0Mask.testBit x then some (localEndsF x) else none)++[(0,1)]

theorem lk2_CE (x : Nat) : lk2 CE (0,0) x=E0 x := lkE x
theorem lk2_CI (x : Nat) : lk2 CI (0,0) x=I0 x := lkI x

theorem localEndsF_eq (x : Nat) : localEndsF x=localEnds x := by
  simp only [localEndsF, lk2_CE, lk2_CI]; rfl

theorem bit_e0' (x : Nat) (hx : x<2697) : bit e0 x=e0Mask.testBit x := by
  show ((List.range 2697).map (fun i => e0Mask.testBit i)).getD x false=_
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx]; rfl

theorem filter_map_filterMap {α β : Type} (p : α → Bool) (f : α → β) : ∀ (l : List α),
    (l.filter p).map f=l.filterMap (fun x => if p x then some (f x) else none)
  | [] => rfl
  | a::l => by
    by_cases h : p a=true
    · simp only [List.filter_cons, h, ite_true, List.map_cons, List.filterMap_cons,
        filter_map_filterMap p f l]
    · simp only [List.filter_cons, h, Bool.false_eq_true, ite_false, List.filterMap_cons,
        filter_map_filterMap p f l]

theorem localPairs_fast : localPairs e0=localFast := by
  show ((List.range 2697).filter (fun x => bit e0 x)).map localEnds++[(0,1)]=localFast
  rw [filter_map_filterMap]
  unfold localFast
  refine congrArg (fun l => l++[(0,1)]) ?_
  apply filterMap_congr'
  intro x hx
  rw [bit_e0' x (List.mem_range.mp hx), localEndsF_eq]

theorem localFast_eq : localFast=Ec.flatten := by decide +kernel

/-! ### The certificate -/

/-- Component minimum (label) of a local face. -/
def Lf (q : Nat) : Nat := lk2 Lc 0 q

/-- The local part with root `r`. -/
def partR (r : Nat) : List Nat := (List.range 1800).filter (fun g => Lf g==r)

/-- Pair checks: shape, count, ranges, labels constant on pairs. -/
def certE : Bool :=
  shape64 Ec && Ec.flatten.length==1798 &&
  Ec.flatten.all (fun p => decide (p.1<1800) && decide (p.2<1800) && Lf p.1==Lf p.2)

/-- Reach certificates of the faces `300k, …, 300k+299` (six chunks keep each kernel check small). -/
def certR (k : Nat) : Bool :=
  (List.range' (300*k) 300).all (certQ Lf (lk2 Pc 0) (lk2 Ic 0) (lk2 Dc 0) (lk2 Ec (0,0)) 1798)

/-- Roots and per-part forest counts. -/
def certC : Bool :=
  (List.range 1800).filter (fun q => Lf q==q)==[0,2] &&
  (Ec.flatten.filter (fun p => Lf p.1==0)).length+1==(partR 0).length &&
  (Ec.flatten.filter (fun p => Lf p.1==2)).length+1==(partR 2).length

theorem certE_true : certE=true := by decide +kernel
theorem certR0 : certR 0=true := by decide +kernel
theorem certR1 : certR 1=true := by decide +kernel
theorem certR2 : certR 2=true := by decide +kernel
theorem certR3 : certR 3=true := by decide +kernel
theorem certR4 : certR 4=true := by decide +kernel
theorem certR5 : certR 5=true := by decide +kernel
theorem certC_true : certC=true := by decide +kernel

theorem certQ_all (q : Nat) (hq : q<1800) :
    certQ Lf (lk2 Pc 0) (lk2 Ic 0) (lk2 Dc 0) (lk2 Ec (0,0)) 1798 q=true := by
  have hk : certR (q/300)=true := by
    have : q/300=0 ∨ q/300=1 ∨ q/300=2 ∨ q/300=3 ∨ q/300=4 ∨ q/300=5 := by omega
    rcases this with h|h|h|h|h|h
    · rw [h]; exact certR0
    · rw [h]; exact certR1
    · rw [h]; exact certR2
    · rw [h]; exact certR3
    · rw [h]; exact certR4
    · rw [h]; exact certR5
  unfold certR at hk
  exact List.all_eq_true.mp hk q (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem cert_parts :
    shape64 Ec=true ∧ Ec.flatten.length=1798 ∧
    (∀ p, p∈Ec.flatten → p.1<1800 ∧ p.2<1800 ∧ Lf p.1=Lf p.2) ∧
    (∀ q, q<1800 → certQ Lf (lk2 Pc 0) (lk2 Ic 0) (lk2 Dc 0) (lk2 Ec (0,0)) 1798 q=true) ∧
    (List.range 1800).filter (fun q => Lf q==q)=[0,2] ∧
    (Ec.flatten.filter (fun p => Lf p.1==0)).length+1=(partR 0).length ∧
    (Ec.flatten.filter (fun p => Lf p.1==2)).length+1=(partR 2).length := by
  have h := certE_true
  have h' := certC_true
  unfold certE at h
  unfold certC at h'
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h h'
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨⟨h5, h6⟩, h7⟩ := h'
  exact ⟨h1, h2, fun p hp => ⟨(h3 p hp).1.1, (h3 p hp).1.2, (h3 p hp).2⟩, certQ_all, h5, h6, h7⟩

/-- The two canonical local assemblies. -/
def partsLoc : List (List Nat) := [partR 0, partR 2]

/-- **Python `tree_parts` on the canonical local forest.** -/
theorem uf_local : ufTreeParts 1800 (List.range 1800) (localPairs e0)=some partsLoc := by
  obtain ⟨hs, hl, hes, hc, hroots, _, _⟩ := cert_parts
  rw [localPairs_fast, localFast_eq]
  have h := uf_cert 1800 Ec.flatten Lf (lk2 Pc 0) (lk2 Ic 0) (lk2 Dc 0) (lk2 Ec (0,0)) 1798 hes
    (fun i hi => by rw [← flatten_getD' Ec hs]; exact getD_mem_lt _ _ _ (by omega)) hc
    (by rw [hroots, hl]; rfl)
  rw [h, hroots]
  rfl

end ConvexUnfolding.SectionI.PropW.LocalComb
