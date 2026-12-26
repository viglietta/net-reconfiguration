import ConvexUnfolding.Nets.Canonical.WRecordMetric

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Forward.Within
open ConvexUnfolding TriangleSemantics PlaneRigidity MaskAdapter MaskPermutation
open SectionI SectionI.PropW SectionI.PropW.Rows SectionI.PropW.FlatBind
open SectionI.PropW.FlatSep SectionJ.Canonical
open SectionH.CountingExterior.ExteriorMesh

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

def labels (u : Nat) : Tri3 :=
  if u = 0 then (2,0,901) else if u = 1 then (1,2,901) else F0 (u-3)

def mark (fc : Nat → Tri3) (i : Nat) (k : Fin 3) := labOf (cid fc i k.val)

def Match (fc : Nat → Tri3) (loc : Nat → Nat) (i : Nat) : Prop :=
  (loc i < 2 ∨ 3 ≤ loc i ∧ loc i < 1800) ∧
  (∃ r : Order, ∀ k, mark fc i k = SectionJ.Labels.labelAt (labels (loc i)) (r.index k)) ∧
  (∀ k, mark fc i k ≤ 901) ∧
  ∃ j, ∀ k : Fin 3, flatQ (pt (cid fc i k.val)) = pieceMap j (wNominalPoint (mark fc i k))

private theorem regular {r i : Nat} (fc : Nat → Tri3) (info : Nat → Nat × Nat)
    (loc : Nat → Nat) (lab : Nat → Tri3)
    (hb : Bound r fc info loc lab i) (hc : wCornerLabels fc lab i = true) : Match fc loc i := by
  obtain ⟨lo,hi,_,sorted,_,_,_,h0,h1,h2⟩ := hb
  have markAt (k : Fin 3) :
      mark fc i k = SectionJ.Labels.labelAt (lab i) k ∧ mark fc i k < 901 := by
    have h := List.all_eq_true.mp hc k.val (List.mem_range.mpr k.isLt)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨h.1.trans ?_,by rw [mark,h.1]; exact h.2⟩
    rcases fin3_cases k with rfl|rfl|rfl <;> rfl
  refine ⟨.inr ⟨lo,hi⟩, ?_,fun k => Nat.le_of_lt (markAt k).2,(info i).1,?_⟩
  · obtain ⟨a,ha⟩ := SectionJ.Labels.sort_order (lab i)
    obtain ⟨b,hb⟩ := SectionJ.Labels.sort_order (F0 (loc i-3))
    refine ⟨SectionJ.Labels.composeOrder b a.inverse,fun k => ?_⟩
    have eq := ha (a.inverse.index k)
    have same : Con.sortLabel (lab i) = Con.sortLabel (F0 (loc i-3)) := by
      rw [Ext.sortLabel_eq,Ext.sortLabel_eq,sorted]
    rw [inverse_index,same,hb] at eq
    rw [labels,ite_eq_right (by omega : loc i ≠ 0),ite_eq_right (by omega : loc i ≠ 1),
      SectionJ.Labels.composeOrder_index,(markAt k).1,eq]
  · intro k
    rw [wNominalPoint,ite_eq_right (Nat.ne_of_lt (markAt k).2),(markAt k).1]
    rcases fin3_cases k with rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2

theorem matchA (i : Nat) (hi : i < 1750) : Match fcA locA i := by
  by_cases h : i < 1748
  · exact regular fcA infoA' locA labA (bindA i h) (w_lab_a i h)
  rcases (show i = 1748 ∨ i = 1749 by omega) with rfl|rfl <;>
    refine ⟨by decide +kernel,.intro .abc ?_,?_,.intro 0 ?_⟩ <;>
    intro k <;> rcases fin3_cases k with rfl|rfl|rfl <;> decide +kernel

theorem matchB (i : Nat) (hi : i < 49) : Match fcB locB i :=
  regular fcB infoB' locB labB (bindB i hi) (List.all_eq_true.mp w_lab_b _ (List.mem_range.mpr hi))

private theorem coverA' :
    ((List.range 1797).filter fun i => ! CanB.bList.contains i).map (·+3) =
      (List.range 1748).map locA := by decide +kernel

private theorem coverB' :
    ((List.range 1797).filter CanB.bList.contains).map (·+3) =
      (List.range 49).map locB := by decide +kernel

theorem coverA (i : Nat) (hi : i < 1797) (a : CanB.bList.contains i = false) :
    ∃ g, g < 1750 ∧ locA g = i+3 := by
  have h : i+3 ∈ (List.range 1748).map locA := by
    rw [← coverA']
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,by rw [a]; rfl⟩,rfl⟩
  obtain ⟨g,hg,eq⟩ := List.mem_map.mp h
  exact ⟨g,Nat.lt_trans (List.mem_range.mp hg) (by decide),eq⟩

theorem coverB (i : Nat) (hi : i < 1797) (a : CanB.bList.contains i = true) :
    ∃ g, g < 49 ∧ locB g = i+3 := by
  have h : i+3 ∈ (List.range 49).map locB := by
    rw [← coverB']
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,a⟩,rfl⟩
  obtain ⟨g,hg,eq⟩ := List.mem_map.mp h
  exact ⟨g,List.mem_range.mp hg,eq⟩

end
end Bridge.Forward.Within
