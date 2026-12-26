module

public import ConvexUnfolding.Nets.Tables.H1MarginEdges00
public import ConvexUnfolding.Nets.Tables.H1MarginEdges01
public import ConvexUnfolding.Nets.Tables.H1MarginEdges02
public import ConvexUnfolding.Nets.Tables.H1MarginEdges03
public import ConvexUnfolding.Nets.Tables.H1MarginEdges04
public import ConvexUnfolding.Nets.Tables.H1MarginEdges05
public import ConvexUnfolding.Nets.Tables.H1MarginEdges06
public import ConvexUnfolding.Nets.Tables.H1MarginEdges07
public import ConvexUnfolding.Nets.Tables.H1MarginEdges08

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Assemble the bounded support checks without another kernel replay of the row arithmetic.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI.H1Cert (edgeTags hubTags)
set_option maxRecDepth 30000

theorem h1HubCaps : hubTags.all h1HubPass = true := by decide +kernel

private theorem h1_all_prefix {α : Type} (xs : List α) (p : α → Bool) (n : Nat)
    (hp : (xs.take n).all p = true) (ht : (xs.drop n).all p = true) : xs.all p = true := by
  calc
    xs.all p = (xs.take n ++ xs.drop n).all p := congrArg (fun ys : List α => ys.all p) (List.take_append_drop n xs).symm
    _ = true := by simp only [List.all_append, hp, ht, Bool.true_and]

theorem h1EdgeCaps : edgeTags.all h1EdgePass = true := by
  apply h1_all_prefix _ _ 16 h1_edge_caps_00
  change (edgeTags.drop 16).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_01
  change (edgeTags.drop 32).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_02
  change (edgeTags.drop 48).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_03
  change (edgeTags.drop 64).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_04
  change (edgeTags.drop 80).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_05
  change (edgeTags.drop 96).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_06
  change (edgeTags.drop 112).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_07
  change (edgeTags.drop 128).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_08
  change (edgeTags.drop 144).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_09
  change (edgeTags.drop 160).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_10
  change (edgeTags.drop 176).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_11
  change (edgeTags.drop 192).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_12
  change (edgeTags.drop 208).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_13
  change (edgeTags.drop 224).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_14
  change (edgeTags.drop 240).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_15
  change (edgeTags.drop 256).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_16
  change (edgeTags.drop 272).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_17
  change (edgeTags.drop 288).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_18
  change (edgeTags.drop 304).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_19
  change (edgeTags.drop 320).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_20
  change (edgeTags.drop 336).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_21
  change (edgeTags.drop 352).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_22
  change (edgeTags.drop 368).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_23
  change (edgeTags.drop 384).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_24
  change (edgeTags.drop 400).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_25
  change (edgeTags.drop 416).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_26
  change (edgeTags.drop 432).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_27
  change (edgeTags.drop 448).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_28
  change (edgeTags.drop 464).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_29
  change (edgeTags.drop 480).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_30
  change (edgeTags.drop 496).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_31
  change (edgeTags.drop 512).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_32
  change (edgeTags.drop 528).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_33
  change (edgeTags.drop 544).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_34
  change (edgeTags.drop 560).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_35
  change (edgeTags.drop 576).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_36
  change (edgeTags.drop 592).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_37
  change (edgeTags.drop 608).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_38
  change (edgeTags.drop 624).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_39
  change (edgeTags.drop 640).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_40
  change (edgeTags.drop 656).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_41
  change (edgeTags.drop 672).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_42
  change (edgeTags.drop 688).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_43
  change (edgeTags.drop 704).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_44
  change (edgeTags.drop 720).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_45
  change (edgeTags.drop 736).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_46
  change (edgeTags.drop 752).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_47
  change (edgeTags.drop 768).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_48
  change (edgeTags.drop 784).all h1EdgePass = true
  apply h1_all_prefix _ _ 16 h1_edge_caps_49
  change (edgeTags.drop 800).all h1EdgePass = true
  apply h1_all_prefix _ _ 13 h1_edge_caps_50
  rfl

set_option maxRecDepth 20000 in
theorem h1GramMemberChecks :
    (List.range 13).all (fun j => decide ((h1GramIds.getD j 0) < h1Grams.length)) = true := by decide +kernel

theorem h1_gram_mem (j : Nat) (hj : j < 13) : h1GramAt j ∈ h1Grams := by
  have hi := of_decide_eq_true (List.all_eq_true.mp h1GramMemberChecks j (List.mem_range.mpr hj))
  unfold h1GramAt
  rw [List.getD_eq_getElem?_getD (l := h1Grams), List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem h1_nominal_edge_cap (j : Nat) (hj : j < 13) (t : Nat × Nat × Nat × Nat)
    (ht : t ∈ edgeTags) : h1RowCap (h1GramAt j) t.1 t.2.1 t.2.2.1 t.2.2.2 1 < -((h1GramAt j).den*2^925) := by
  have he := List.all_eq_true.mp h1EdgeCaps t ht
  exact of_decide_eq_true (List.all_eq_true.mp he _ (h1_gram_mem j hj))

theorem h1_nominal_hub_caps (j : Nat) (hj : j < 13) (t : Nat × Nat × Nat) (ht : t ∈ hubTags) :
    let m := h1GramAt j
    let sgn : Int := if t.1 == 1 then -1 else 1
    h1RowCap m 3 4 t.2.1 t.2.2 sgn < -(m.den*2^925) ∧
    h1RowCap m 3 14 t.2.1 t.2.2 sgn < -(m.den*2^925) := by
  have he := List.all_eq_true.mp h1HubCaps t ht
  have hh := List.all_eq_true.mp he _ (h1_gram_mem j hj)
  simpa only [h1RowPass, Bool.and_eq_true, decide_eq_true_eq] using hh

end ConvexUnfolding.SectionJ.Registered
