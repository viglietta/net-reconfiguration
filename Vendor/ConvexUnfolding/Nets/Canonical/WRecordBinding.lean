module

public import ConvexUnfolding.Nets.Canonical.WFootprintBinding
public import ConvexUnfolding.Nets.Canonical.WHeightBinding
public import ConvexUnfolding.Nets.Canonical.WViewCoverage
public import ConvexUnfolding.Nets.Assembly.RankTable

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Matching W corner order on the actual traversal records

The W table corner labels recover each full-face record up to a permutation.
The same permutation acts on the selected footprint and height, including
the two source faces in A.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.FlatSep ConvexUnfolding.SectionI.PropW.FlatBind
open ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

noncomputable section

def wTableFace (x : W) (fc : Nat → Tri3) (i : Nat) : Tri3 :=
  (wOriginalLabel x (cid fc i 0),wOriginalLabel x (cid fc i 1),wOriginalLabel x (cid fc i 2))

theorem w_face_corner (x : W) (fc : Nat → Tri3) (i : Nat) (k : Fin 3) :
    Labels.labelAt (wTableFace x fc i) k=wOriginalLabel x (cid fc i k.val) := by
  rcases fin3_cases k with rfl|rfl|rfl <;> rfl

theorem w_sorted_shift (x : W) (fc : Nat → Tri3)
    (loc : Nat → Nat) (lab : Nat → Tri3) (i : Nat) (h3 : 3≤loc i)
    (hflat : Ext.sortTri (lab i)=Ext.sortTri (F0 (loc i-3)))
    (hl : wCornerLabels fc lab i=true) :
    Ext.sortTri (wTableFace x fc i)=Ext.Tg (srcN x) (loc i) := by
  have hw (k : Nat) (hk : k<3) : wOriginalLabel x (cid fc i k)=sh (srcN x) (cornerId (lab i) k) := by
    have h := List.all_eq_true.mp hl k (List.mem_range.mpr hk)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [wOriginalLabel,h.1,if_neg (by omega)]
  have he : wTableFace x fc i=mapLabels (sh (srcN x)) (lab i) := by
    unfold wTableFace
    rw [hw 0 (by decide),hw 1 (by decide),hw 2 (by decide)]
    rfl
  rw [he,Ext.sortTri_sh,hflat]
  exact (Ext.Tg_3 (srcN x) (loc i-3)).symm.trans (congrArg (Ext.Tg (srcN x)) (by omega))

private theorem w_regular_sorted (x : W) (r : Nat) (fc : Nat → Tri3) (info : Nat → Nat × Nat)
    (loc : Nat → Nat) (lab : Nat → Tri3) (i : Nat) (hb : Bound r fc info loc lab i)
    (hl : wCornerLabels fc lab i=true) :
    Ext.sortTri (wTableFace x fc i)=Ext.Tg (srcN x) (loc i) :=
  w_sorted_shift x fc loc lab i hb.1 hb.2.2.2.1 hl

private theorem w_a_sorted (x : W) (i : Nat) (hi : i<1750) :
    Ext.sortTri (wTableFace x fcA i)=Ext.Tg (srcN x) (locA i) := by
  by_cases h : i<1748
  · exact w_regular_sorted x 0 fcA infoA' locA labA i (bindA i h) (w_lab_a i h)
  · rcases (show i=1748 ∨ i=1749 by omega) with rfl|rfl
    · change Ext.sortTri (2,0,285)=(0,2,285)
      decide
    · change Ext.sortTri (1,2,285)=(1,2,285)
      decide

private theorem w_b_sorted (x : W) (i : Nat) (hi : i<49) :
    Ext.sortTri (wTableFace x fcB i)=Ext.Tg (srcN x) (locB i) :=
  w_regular_sorted x 2 fcB infoB' locB labB i (bindB i hi)
    (List.all_eq_true.mp w_lab_b i (List.mem_range.mpr hi))

private theorem w_order_of_sorted (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (part : List Nat) (hp : part∈parts x)
    (fc : Nat → Tri3) (i l : Nat) (hl : l<1800) (hf : Ext.phiN (srcN x) l∈part)
    (hs : Ext.sortTri (wTableFace x fc i)=Ext.Tg (srcN x) l) :
    ∃ p : Order, ∀ k : Fin 3,
      viewLabel x (canonicalA x part) (canonicalG x)
        (fullViewRecord x part (Ext.phiN (srcN x) l)) k=
          wOriginalLabel x (cid fc i (p.index k).val) := by
  let f := Ext.phiN (srcN x) l
  obtain ⟨q,hq⟩ := full_view_record_order x src hx part hp f hf
  obtain ⟨r,hr⟩ := Labels.sort_order (CanB.FF (srcN x) f)
  obtain ⟨s,ht⟩ := Labels.sort_order (wTableFace x fc i)
  have he : Con.sortLabel (CanB.FF (srcN x) f)=Con.sortLabel (wTableFace x fc i) := by
    simp only [Ext.sortLabel_eq]
    rw [show Ext.sortTri (CanB.FF (srcN x) f)=Ext.Tg (srcN x) l from
      Ext.tri_phiN _ _ (LocalComb.srcN_pos x src hx) hl,hs]
  refine ⟨Labels.composeOrder s (Labels.composeOrder r.inverse q),?_⟩
  intro k
  have hf' := hr (r.inverse.index (q.index k))
  rw [inverse_index,he,ht,w_face_corner] at hf'
  rw [hq,hf'.symm,Labels.composeOrder_index,Labels.composeOrder_index]

theorem w_a_record_order (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (i : Nat) (hi : i<1750) :
    ∃ p : Order, ∀ k : Fin 3,
      viewLabel x (canonicalA x (wPartA x)) (canonicalG x)
        (fullViewRecord x (wPartA x) (Ext.phiN (srcN x) (locA i))) k=
          wOriginalLabel x (cid fcA i (p.index k).val) := by
  have hl : locA i∈LocalComb.partR 0 := by
    by_cases h : i<1748
    · exact (bindA i h).2.2.1
    · rcases (show i=1748 ∨ i=1749 by omega) with rfl|rfl <;> decide +kernel
  have hh := List.mem_range.mp (List.mem_filter.mp hl).1
  apply w_order_of_sorted x src hx _ (List.mem_cons_self ..) fcA i _ hh _ (w_a_sorted x i hi)
  exact List.mem_map.mpr ⟨_,hl,rfl⟩

theorem w_b_record_order (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (i : Nat) (hi : i<49) :
    ∃ p : Order, ∀ k : Fin 3,
      viewLabel x (canonicalA x (wPartB x)) (canonicalG x)
        (fullViewRecord x (wPartB x) (Ext.phiN (srcN x) (locB i))) k=
          wOriginalLabel x (cid fcB i (p.index k).val) := by
  have hl := (bindB i hi).2.2.1
  apply w_order_of_sorted x src hx _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    fcB i _ (bindB i hi).2.1 _ (w_b_sorted x i hi)
  exact List.mem_map.mpr ⟨_,hl,rfl⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- One permutation simultaneously binds selected placement and corner height. -/
private theorem w_record_data (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (part : List Nat) (record : Nat)
    (fc : Nat → Tri3) (face piece : Nat)
    (order : ∃ p : Order, ∀ k : Fin 3, viewLabel x (canonicalA x part) (canonicalG x) record k=
      wOriginalLabel x (cid fc face (p.index k).val))
    (loc : ∀ k : Nat, k<3 → flatQ (pt (cid fc face k))=
      pieceMap piece (Ext.refP o (wOriginalLabel x (cid fc face k))))
    (hi : ∀ k : Nat, k<3 → cid fc face k<946) :
    ∃ p : Order, ∀ k : Fin 3,
      let j := cid fc face (p.index k).val
      flatQ (pt j)=pieceMap piece (viewPoint x (canonicalA x part) (canonicalG x) o record k) ∧
      (viewHeight x (canonicalA x part) (canonicalG x) o record k-hgt (wParameters x o) j).abs≤
        Perturb.heightError (srcN x) (srcT x) := by
  obtain ⟨p,hp⟩ := order
  refine ⟨p,?_⟩
  intro k j
  simp only [viewHeight,viewPoint,hp]
  exact ⟨loc _ (p.index k).isLt,w_height_error H x src hx o hr j (hi _ (p.index k).isLt)⟩

private theorem w_a_ids : (List.range 1750).all
    (fun i => (List.range 3).all (fun k => decide (cid fcA i k<946)))=true := by decide +kernel

private theorem w_b_ids : (List.range 49).all
    (fun i => (List.range 3).all (fun k => decide (cid fcB i k<946)))=true := by decide +kernel

theorem w_a_record_data (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (i : Nat) (hi : i<1750) :
    let part := wPartA x
    let r := fullViewRecord x part (Ext.phiN (srcN x) (locA i))
    ∃ p : Order, ∀ k : Fin 3,
      let j := cid fcA i (p.index k).val
      flatQ (pt j)=pieceMap (infoA' i).1 (viewPoint x (canonicalA x part) (canonicalG x) o r k) ∧
      (viewHeight x (canonicalA x part) (canonicalG x) o r k-hgt (wParameters x o) j).abs≤
        Perturb.heightError (srcN x) (srcT x) := by
  intro part r
  exact w_record_data H x src hx o hr part r fcA i (infoA' i).1 (w_a_record_order x src hx i hi)
    (fun k hk => w_a_reference_point H x src hx o hr i k hi hk)
    (fun k hk => of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp w_a_ids i (List.mem_range.mpr hi)) k (List.mem_range.mpr hk)))

theorem w_b_record_data (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (i : Nat) (hi : i<49) :
    let part := wPartB x
    let r := fullViewRecord x part (Ext.phiN (srcN x) (locB i))
    ∃ p : Order, ∀ k : Fin 3,
      let j := cid fcB i (p.index k).val
      flatQ (pt j)=pieceMap (infoB' i).1 (viewPoint x (canonicalA x part) (canonicalG x) o r k) ∧
      (viewHeight x (canonicalA x part) (canonicalG x) o r k-hgt (wParameters x o) j).abs≤
        Perturb.heightError (srcN x) (srcT x) := by
  intro part r
  exact w_record_data H x src hx o hr part r fcB i (infoB' i).1 (w_b_record_order x src hx i hi)
    (fun k hk => w_b_reference_point H x src hx o hr i k hi hk)
    (fun k hk => of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp w_b_ids i (List.mem_range.mpr hi)) k (List.mem_range.mpr hk)))

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_a_record_order
#print axioms ConvexUnfolding.SectionJ.Canonical.w_b_record_order
