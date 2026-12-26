module

public import ConvexUnfolding.Nets.TheoremT.ExteriorCandidateSupport
public import ConvexUnfolding.Nets.TheoremT.ExteriorCommonList

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact rows and supporting directions of singleton and full-edge contacts
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionJ.TheoremT.SourcePhase

theorem point_contact_shape (a b : List Q2) (R : List Row) (hc : classifyPair a b=.point R) :
    ∃ p, p∈a ∧ p∈b ∧ interVerts a b=[p] ∧
      R=(axisDirections a b).map (fun d => (a.idxOf p,b.idxOf p,d)) := by
  let V := interVerts a b
  unfold classifyPair at hc
  dsimp only at hc
  split at hc
  · cases hc
  · split at hc
    · cases hc
    · split at hc
      · cases hc
      · split at hc
        next h1 =>
          split at hc
          next h =>
            let p := V.headD (0,0)
            have hmem := common_mem a b p h
            have hv : V=[p] := by
              change V.length=1 at h1
              cases he : V with
              | nil => simp [he] at h1
              | cons z zs =>
                have : zs=[] := List.eq_nil_of_length_eq_zero (by simpa [he] using h1)
                subst zs; simp [p,he]
            exact ⟨p,hmem.1,hmem.2,hv,(Contact.point.inj hc).symm⟩
          next => cases hc
        next =>
          repeat' split at hc
          all_goals cases hc

theorem edge_contact_shape_raw (a b : List Q2) (R : List Row) (hc : classifyPair a b=.edge R) :
    let V := interVerts a b
    let p := minQ2 V
    let r := maxQ2 V
    2≤V.length ∧ p∈a ∧ p∈b ∧ r∈a ∧ r∈b ∧
      ∃ d∈axisDirections a b, det2 d (sub2 r p)=0 ∧
        R=[(a.idxOf p,b.idxOf p,d),(a.idxOf r,b.idxOf r,d)] := by
  unfold classifyPair at hc
  dsimp only at hc
  split at hc
  · cases hc
  · split at hc
    · cases hc
    · split at hc
      · cases hc
      · split at hc
        · split at hc <;> cases hc
        · split at hc
          next h2 =>
            split at hc
            next h =>
              split at hc
              next d hd =>
                obtain ⟨_,hp,hr,_⟩ := h
                obtain ⟨hpa,hpb⟩ := common_mem a b _ hp
                obtain ⟨hra,hrb⟩ := common_mem a b _ hr
                have hold := List.find?_some hd
                exact ⟨h2,hpa,hpb,hra,hrb,d,List.mem_of_find?_eq_some hd,
                  _root_.of_decide_eq_true hold,(Contact.edge.inj hc).symm⟩
              next => cases hc
            next => cases hc
          next => cases hc

def lexLe (x y : Q2) : Prop := x.1<y.1 ∨ x.1=y.1 ∧ x.2≤y.2

theorem lex_le_trans {x y z : Q2} (h : lexLe x y) (h' : lexLe y z) : lexLe x z := by
  unfold lexLe at *; grind

theorem fold_lower (op : Q2 → Q2 → Q2) (h : ∀ x y, lexLe (op x y) x ∧ lexLe (op x y) y)
    (l : List Q2) (z : Q2) :
    lexLe (l.foldl op z) z ∧ ∀ w∈l, lexLe (l.foldl op z) w := by
  induction l generalizing z with
  | nil => exact ⟨Or.inr ⟨rfl,Rat.le_refl⟩,fun _ hm => False.elim (List.not_mem_nil hm)⟩
  | cons a l ih =>
    obtain ⟨hl,hm⟩ := ih (op z a)
    refine ⟨lex_le_trans hl (h z a).1,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact lex_le_trans hl (h z _).2
    · exact hm _ hw

theorem fold_upper (op : Q2 → Q2 → Q2) (h : ∀ x y, lexLe x (op x y) ∧ lexLe y (op x y))
    (l : List Q2) (z : Q2) :
    lexLe z (l.foldl op z) ∧ ∀ w∈l, lexLe w (l.foldl op z) := by
  induction l generalizing z with
  | nil => exact ⟨Or.inr ⟨rfl,Rat.le_refl⟩,fun _ hm => False.elim (List.not_mem_nil hm)⟩
  | cons a l ih =>
    obtain ⟨hl,hm⟩ := ih (op z a)
    refine ⟨lex_le_trans (h z a).1 hl,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact lex_le_trans (h z _).2 hl
    · exact hm _ hw

theorem two_extrema_ne (l : List Q2) (hl : 2≤l.length) (hn : l.Nodup) : minQ2 l≠maxQ2 l := by
  have cmp (x y : Q2) : ltQ2 x y=true ↔ x.1<y.1 ∨ x.1=y.1 ∧ x.2<y.2 := by simp [ltQ2]
  have lower (x y : Q2) : let z := if ltQ2 y x then y else x; lexLe z x ∧ lexLe z y := by
    dsimp only; split <;> simp only [cmp] at * <;> unfold lexLe <;> grind
  have upper (x y : Q2) : let z := if ltQ2 x y then y else x; lexLe x z ∧ lexLe y z := by
    dsimp only; split <;> simp only [cmp] at * <;> unfold lexLe <;> grind
  have hmin (w : Q2) (hw : w∈l) : lexLe (minQ2 l) w := (fold_lower _ lower l _).2 w hw
  have hmax (w : Q2) (hw : w∈l) : lexLe w (maxQ2 l) := (fold_upper _ upper l _).2 w hw
  intro he
  have same (w : Q2) (hw : w∈l) : w=maxQ2 l := by
    have h1 := hmin w hw
    rw [he] at h1
    have h2 := hmax w hw
    unfold lexLe at h1 h2
    apply Prod.ext <;> grind
  have hsub : l ⊆ [maxQ2 l] := fun w hw => List.mem_singleton.mpr (same w hw)
  have hh := hn.length_le_of_subset hsub
  simp only [List.length_cons,List.length_nil] at hh
  omega

theorem edge_contact_shape (s t : Triangle Rat) (R : List Row)
    (hc : classifyPair (corners3 s) (corners3 t)=.edge R) :
    ∃ p r d, p≠r ∧ p∈corners3 s ∧ p∈corners3 t ∧ r∈corners3 s ∧ r∈corners3 t ∧
      d∈axisDirections (corners3 s) (corners3 t) ∧ det2 d (sub2 r p)=0 ∧
      R=[((corners3 s).idxOf p,(corners3 t).idxOf p,d),((corners3 s).idxOf r,(corners3 t).idxOf r,d)] := by
  let V := interVerts (corners3 s) (corners3 t)
  obtain ⟨hl,hps,hpt,hrs,hrt,d,hd,hpar,he⟩ := edge_contact_shape_raw _ _ R hc
  have vnd : V.Nodup := dedup_nodup _
  exact ⟨minQ2 V,maxQ2 V,d,two_extrema_ne V hl vnd,hps,hpt,hrs,hrt,hd,hpar,he⟩

#print axioms point_contact_shape
#print axioms edge_contact_shape
end ConvexUnfolding.SectionK.ExteriorSAT
