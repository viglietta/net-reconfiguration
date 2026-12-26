module

public import ConvexUnfolding.Nets.TheoremT.OrientationFacts

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Opposite sides from cyclic label order
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

def cornerSense (a b : Fin 3) : Bool := (a.val+1)%3==b.val

def cornerSign (a b : Fin 3) : Rat := if cornerSense a b then 1 else -1

theorem cornerSense_reverse (a b : Fin 3) (hab : a≠b) : cornerSense b a= !cornerSense a b := by
  rcases fin3_cases a with rfl|rfl|rfl <;> rcases fin3_cases b with rfl|rfl|rfl
  all_goals first | exact False.elim (hab rfl) | rfl

theorem cornerSign_reverse (a b : Fin 3) (hab : a≠b) : cornerSign b a= -cornerSign a b := by
  unfold cornerSign
  rw [cornerSense_reverse a b hab]
  cases cornerSense a b <;> decide

theorem dirIn_cornerSense (t : Tri)
    (hinj : ∀ a b : Fin 3, Labels.labelAt t a=Labels.labelAt t b → a=b)
    (a b : Fin 3) (hab : a≠b) :
    Fib.DF.dirIn t (Labels.labelAt t a) (Labels.labelAt t b)=cornerSense a b := by
  have h01 : t.1≠t.2.1 := fun h => (show (0:Fin 3)≠1 by decide) (hinj 0 1 h)
  have h12 : t.2.1≠t.2.2 := fun h => (show (1:Fin 3)≠2 by decide) (hinj 1 2 h)
  have h02 : t.1≠t.2.2 := fun h => (show (0:Fin 3)≠2 by decide) (hinj 0 2 h)
  rcases fin3_cases a with rfl|rfl|rfl <;> rcases fin3_cases b with rfl|rfl|rfl
  all_goals first | exact False.elim (hab rfl) | skip
  all_goals simp [Fib.DF.dirIn,Labels.labelAt,cornerSense,h01,h12,h02,Ne.symm h01,Ne.symm h12,Ne.symm h02]

theorem orient_cornerSign (t : Triangle Rat) (a b : Fin 3) (hab : a≠b) :
    orient (corner t a) (corner t b) (corner t (remaining a b))=
      cornerSign a b*orient t.a t.b t.c := by
  rcases fin3_cases a with rfl|rfl|rfl <;> rcases fin3_cases b with rfl|rfl|rfl
  all_goals first | exact False.elim (hab rfl) | skip
  all_goals simp [corner,remaining,cornerSign,cornerSense]
  all_goals unfold orient
  all_goals grind

theorem exterior_sign_at_edge (N z : Nat) (hz : z<2697) (hnp : isPortB (E0 z)=false)
    (a b c d : Fin 3) (hab : a≠b) (hcd : c≠d)
    (ha : Labels.labelAt ((extFaces N).getD (I0 z).1 (0,0,0)) a=(shiftPair N (E0 z)).1)
    (hb : Labels.labelAt ((extFaces N).getD (I0 z).1 (0,0,0)) b=(shiftPair N (E0 z)).2)
    (hc : Labels.labelAt ((extFaces N).getD (I0 z).2 (0,0,0)) c=(shiftPair N (E0 z)).1)
    (hd : Labels.labelAt ((extFaces N).getD (I0 z).2 (0,0,0)) d=(shiftPair N (E0 z)).2) :
    cornerSign a b*cornerSign c d= -1 := by
  obtain ⟨hfg,hg⟩ := exterior_index_bounds z hz hnp
  have hf : (I0 z).1<1797 := by omega
  rw [X1H.extFaces_getD N _ hf,labelAt_shift] at ha hb
  rw [X1H.extFaces_getD N _ hg,labelAt_shift] at hc hd
  have ha' := sh_eq.mp ha
  have hb' := sh_eq.mp hb
  have hc' := sh_eq.mp hc
  have hd' := sh_eq.mp hd
  have h0 := dirIn_cornerSense (F0 (I0 z).1) (fixed_face_injective _ hf) a b hab
  have h0' := dirIn_cornerSense (F0 (I0 z).1) (fixed_face_injective _ hf) b a (Ne.symm hab)
  have h1 := dirIn_cornerSense (F0 (I0 z).2) (fixed_face_injective _ hg) c d hcd
  have h1' := dirIn_cornerSense (F0 (I0 z).2) (fixed_face_injective _ hg) d c (Ne.symm hcd)
  rw [ha',hb'] at h0 h0'
  rw [hc',hd'] at h1 h1'
  have hh := (fixed_incidence_orientation z hz hnp).1
  rw [h0,h0',h1,h1',cornerSense_reverse a b hab,cornerSense_reverse c d hcd] at hh
  cases hs : cornerSense a b <;> cases ht : cornerSense c d <;> simp_all [cornerSign]

theorem exterior_sign_shared (N z : Nat) (hz : z<2697) (hnp : isPortB (E0 z)=false)
    (a b c d : Fin 3) (hab : a≠b) (hcd : c≠d)
    (ha : Labels.labelAt ((extFaces N).getD (I0 z).1 (0,0,0)) a=
      Labels.labelAt ((extFaces N).getD (I0 z).2 (0,0,0)) c)
    (hb : Labels.labelAt ((extFaces N).getD (I0 z).1 (0,0,0)) b=
      Labels.labelAt ((extFaces N).getD (I0 z).2 (0,0,0)) d) :
    cornerSign a b*cornerSign c d= -1 := by
  obtain ⟨hfg,hg⟩ := exterior_index_bounds z hz hnp
  have hf : (I0 z).1<1797 := by omega
  rcases exterior_common_corner N z hz hnp a c ha with ha'|ha' <;>
    rcases exterior_common_corner N z hz hnp b d hb with hb'|hb'
  · exact False.elim (hab (exterior_label_injective N _ hf a b (ha'.trans hb'.symm)))
  · exact exterior_sign_at_edge N z hz hnp a b c d hab hcd ha' hb' (ha.symm.trans ha') (hb.symm.trans hb')
  · have h := exterior_sign_at_edge N z hz hnp b a d c (Ne.symm hab) (Ne.symm hcd)
      hb' ha' (hb.symm.trans hb') (ha.symm.trans ha')
    rw [cornerSign_reverse a b hab,cornerSign_reverse c d hcd] at h
    grind
  · exact False.elim (hab (exterior_label_injective N _ hf a b (ha'.trans hb'.symm)))

/-- Any two corresponding shared corners of a retained nominal hinge place
its two third vertices on opposite sides. -/
theorem nominal_hinge_opposite (P : Nat → Q2) (N : Nat) (e : List Bool)
    (hP : FootprintAt P N) (hd : decode N e=true) (z : Nat) (hz : z<2697)
    (hnp : isPortB (E0 z)=false) (a b c d : Fin 3) (hab : a≠b) (hcd : c≠d)
    (ha : Labels.labelAt (lface (layoutOf P N e) (I0 z).1) a=
      Labels.labelAt (lface (layoutOf P N e) (I0 z).2) c)
    (hb : Labels.labelAt (lface (layoutOf P N e) (I0 z).1) b=
      Labels.labelAt (lface (layoutOf P N e) (I0 z).2) d) :
    Opposite (corner (nominalLayout P N e (I0 z).1) a) (corner (nominalLayout P N e (I0 z).1) b)
      (corner (nominalLayout P N e (I0 z).1) (remaining a b))
      (corner (nominalLayout P N e (I0 z).2) (remaining c d)) := by
  obtain ⟨hfg,hg⟩ := exterior_index_bounds z hz hnp
  have hf : (I0 z).1<1797 := by omega
  have hoa := congrArg (lorig N (layoutOf P N e)) ha
  have hob := congrArg (lorig N (layoutOf P N e)) hb
  rw [table_corner_origin P N e _ hf a,table_corner_origin P N e _ hg c] at hoa
  rw [table_corner_origin P N e _ hf b,table_corner_origin P N e _ hg d] at hob
  have hsign := exterior_sign_shared N z hz hnp a b c d hab hcd hoa hob
  have hpa : corner (nominalLayout P N e (I0 z).1) a=corner (nominalLayout P N e (I0 z).2) c :=
    by
      rw [nominal_corner_table,nominal_corner_table]
      exact congrArg (lP P N (layoutOf P N e)) ha
  have hpb : corner (nominalLayout P N e (I0 z).1) b=corner (nominalLayout P N e (I0 z).2) d :=
    by
      rw [nominal_corner_table,nominal_corner_table]
      exact congrArg (lP P N (layoutOf P N e)) hb
  have h0 := orient_cornerSign (nominalLayout P N e (I0 z).1) a b hab
  have h1 := orient_cornerSign (nominalLayout P N e (I0 z).2) c d hcd
  rw [← hpa,← hpb] at h1
  have hpos0 := nominal_layout_positive P N e hP hd _ hf
  have hpos1 := nominal_layout_positive P N e hP hd _ hg
  unfold Opposite
  rw [h0,h1]
  cases hs : cornerSense a b <;> cases ht : cornerSense c d
  all_goals simp [cornerSign,hs,ht] at hsign ⊢
  all_goals grind only

#print axioms exterior_sign_shared
#print axioms nominal_hinge_opposite
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
