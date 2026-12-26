module

public import ConvexUnfolding.Nets.Canonical.WSelectedCorT
public import ConvexUnfolding.Nets.Canonical.WGluedClassData
public import ConvexUnfolding.Nets.Strong.StrongTreeChecker

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Actual strong-checker marks for the W corner classes

The same propagation applies to physical vertex positions and to the
topmost pair of record and corner indices used by the literal glue mask.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.MaskPermutation ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.Strong.StrongTreeChecker
open ConvexUnfolding.SectionJ.Development

noncomputable section

def wRespectsHinges {α : Type} (I : DeterministicTreeChecker.Input) (Q : Nat → Fin 3 → α) : Prop :=
  ∀ i, 0<i → i<I.length → Q i 0=Q (DeterministicTreeChecker.parent I i) (DeterministicTreeChecker.left I i) ∧
    Q i 1=Q (DeterministicTreeChecker.parent I i) (DeterministicTreeChecker.right I i)

theorem w_two_named_values {α : Type} (F G : Fin 3 → Nat) (Q R : Fin 3 → α) (a b c d : Fin 3)
    (h : ∃ i j k l, i≠j ∧ F i=G k ∧ F j=G l ∧ Q i=R k ∧ Q j=R l)
    (ht : ∀ i j, F i=G j ↔ (i=a ∧ j=c) ∨ (i=b ∧ j=d)) : Q a=R c ∧ Q b=R d := by
  obtain ⟨i,j,k,l,hn,h0,h1,h2,h3⟩ := h
  rcases (ht i k).mp h0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases (ht j l).mp h1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact False.elim (hn rfl)
  · exact ⟨h2,h3⟩
  · exact ⟨h3,h2⟩
  · exact False.elim (hn rfl)

theorem w_two_hinge_values {α : Type} (I : DeterministicTreeChecker.Input)
    (hv : DeterministicTreeChecker.InputValid I) (F : Nat → Fin 3 → Nat) (Q : Nat → Fin 3 → α)
    (hf : wRespectsHinges I F) (hq : wRespectsHinges I Q) (r t : Nat) (o p : Order)
    (h : wTraversalHinge I r t) :
    ∃ i j k l, i≠j ∧ F r (o.inverse.index i)=F t (p.inverse.index k) ∧ F r (o.inverse.index j)=F t (p.inverse.index l) ∧
      Q r (o.inverse.index i)=Q t (p.inverse.index k) ∧ Q r (o.inverse.index j)=Q t (p.inverse.index l) := by
  obtain ⟨g,hg,hb,he⟩ := h
  let a := DeterministicTreeChecker.left I g
  let b := DeterministicTreeChecker.right I g
  have hn : a≠b := (hv.2.2 g hg hb).2.1
  obtain ⟨h0,h1⟩ := hf g hg hb
  obtain ⟨h2,h3⟩ := hq g hg hb
  have inj (i j : Fin 3) (h : o.index i=o.index j) : i=j := by simpa only [index_inverse] using congrArg o.inverse.index h
  rcases he with ⟨er,et⟩|⟨er,et⟩ <;> rw [er,et]
  · refine ⟨o.index a,o.index b,p.index 0,p.index 1,fun e => hn (inj _ _ e),?_⟩
    simpa only [index_inverse] using And.intro h0.symm ⟨h1.symm,h2.symm,h3.symm⟩
  · refine ⟨o.index 0,o.index 1,p.index a,p.index b,fun e => (by decide : (0:Fin 3)≠1) (inj _ _ e),?_⟩
    simpa only [index_inverse] using And.intro h0 ⟨h1,h2,h3⟩

def wPickValue {α : Type} {x : W} {o : SectionD.BinarySourceAssembly.Output} (d : WSelectedLayout x o)
    (Q : Nat → Fin 3 → α) (g k : Nat) : α := Q (wRecord x d.part d.loc g) ((d.order g).inverse.index (wFiniteCorner k))

theorem w_selected_hinge_values {α : Type} (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (d : WSelectedLayout x o) (Q : Nat → Fin 3 → α)
    (hq : wRespectsHinges (canonicalInput x d.part) Q) (s : Step) (hs : s∈d.steps) (hn : sG s≠sF s) :
    wPickValue d Q (sG s) (sKa s)=wPickValue d Q (sF s) (sFa s) ∧
      wPickValue d Q (sG s) (sKb s)=wPickValue d Q (sF s) (sFb s) := by
  let r := wRecord x d.part d.loc
  let lab := viewLabel x (canonicalA x d.part) (canonicalG x)
  let R := d.order (sG s)
  let T := d.order (sF s)
  obtain ⟨hg,hf⟩ := d.bounded s hs
  have ht := w_retained_traversal x src hx d.part d.isPart _ _ (d.member _ hg) (d.member _ hf) (d.kept s hs hn)
  have hv := canonical_view_valid x src hx d.part d.isPart
  have he := w_two_hinge_values _ (canonical_input_valid x src hx d.part d.isPart) lab Q
    (view_labels_glued x src hx _ _ (canonical_A_inside x src hx d.part d.isPart) hv.1 hv.2) hq
      (r (sG s)) (r (sF s)) R T ht
  have hh := d.hinges s hs
  simp only [wListedHinge,hn,ite_false,decide_eq_true_eq] at hh
  obtain ⟨_,_,ha,hb,_,hc,hd,_⟩ := hh
  let a : Fin 3 := ⟨sKa s,ha⟩
  let b : Fin 3 := ⟨sKb s,hb⟩
  let c : Fin 3 := ⟨sFa s,hc⟩
  let e : Fin 3 := ⟨sFb s,hd⟩
  have hl (i j : Fin 3) : lab (r (sG s)) (R.inverse.index i)=lab (r (sF s)) (T.inverse.index j) ↔
      (i=a ∧ j=c) ∨ (i=b ∧ j=e) := by
    dsimp only [lab,r,R,T]
    rw [d.ordered _ hg,d.ordered _ hf,inverse_index,inverse_index,
      w_shared_hinge_labels x (LocalComb.srcN_pos x src hx) d.fc s (List.all_eq_true.mp d.labels s hs) hn _ _ i.isLt j.isLt]
    simp only [← show a.val=sKa s from rfl,← show b.val=sKb s from rfl,
      ← show c.val=sFa s from rfl,← show e.val=sFb s from rfl,Fin.val_inj]
  have hval := w_two_named_values _ _ _ _ a b c e he hl
  simpa only [wPickValue,show wFiniteCorner (sKa s)=a from w_finite_corner a,
    show wFiniteCorner (sKb s)=b from w_finite_corner b,show wFiniteCorner (sFa s)=c from w_finite_corner c,
    show wFiniteCorner (sFb s)=e from w_finite_corner e] using hval

theorem w_selected_class {α : Type} (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (d : WSelectedLayout x o) (rep : Nat → Nat → Nat)
    (he : d.steps.all (wClassStep rep)=true) (Q : Nat → Fin 3 → α)
    (hq : wRespectsHinges (canonicalInput x d.part) Q)
    (a i b j : Nat) (ha : a<d.n) (hb : b<d.n) (hi : i<3) (hj : j<3) (hm : rep a i=rep b j) :
    wPickValue d Q a i=wPickValue d Q b j :=
  w_classes_glued (wPickValue d Q) rep d.steps d.ready
    (fun s hs => ⟨List.all_eq_true.mp he s hs,w_selected_hinge_values x src hx o d Q hq s hs⟩)
      a i b j (d.covered a ha) (d.covered b hb) hi hj hm

theorem w_selected_mark (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (d : WSelectedLayout x o) (rep : Nat → Nat → Nat)
    (he : d.steps.all (wClassStep rep)=true) (a i b j : Nat)
    (ha : a<d.n) (hb : b<d.n) (hi : i<3) (hj : j<3) (hm : rep a i=rep b j) :
    glueMask (canonicalInput x d.part) (wRecord x d.part d.loc a) (wRecord x d.part d.loc b)
      ((d.order a).inverse.index (wFiniteCorner i))=true := by
  let I := canonicalInput x d.part
  let key := fun (g : Nat) (k : Fin 3) => top I g k.val
  have hv := canonical_input_valid x src hx d.part d.isPart
  have hq : wRespectsHinges I key := by
    intro g hp hg
    exact ⟨top_hinge I hv g hp hg 0 (Or.inl rfl),top_hinge I hv g hp hg 1 (Or.inr rfl)⟩
  have hh := w_selected_class x src hx o d rep he key hq a i b j ha hb hi hj hm
  let k := (d.order b).inverse.index (wFiniteCorner j)
  change top I _ _=top I _ k.val at hh
  unfold glueMask
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  rcases fin3_cases k with e|e|e <;> rw [e] at hh
  · exact Or.inl (Or.inl hh)
  · exact Or.inl (Or.inr hh)
  · exact Or.inr hh

theorem w_selected_developed_corners (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (d : WSelectedLayout x o) (rep : Nat → Nat → Nat)
    (he : d.steps.all (wClassStep rep)=true) (X L : Nat → Triangle Rat) (hu : Unfolding (canonicalInput x d.part) X)
    (a i b j : Nat) (ha : a<d.n) (hb : b<d.n) (hi : i<3) (hj : j<3) (hm : rep a i=rep b j) :
    corner (wPhysicalDevelopment d L X a) (wFiniteCorner i)=corner (wPhysicalDevelopment d L X b) (wFiniteCorner j) := by
  let Q := fun g => corner (X g)
  have hq : wRespectsHinges (canonicalInput x d.part) Q := by
    intro g hg hp
    obtain ⟨_,h0,h1⟩ := hu.1 g hg hp
    exact ⟨h0,h1⟩
  have hh := w_selected_class x src hx o d rep he Q hq a i b j ha hb hi hj hm
  simp only [wPhysicalDevelopment,inverseLayout,wPullRecord,corner_map,corner_permute]
  exact congrArg _ hh

open ConvexUnfolding.SectionI.Strong.ClosedContact ConvexUnfolding.SectionI.Strong.StrongTreeChecker

def wPhysicalMark {x : W} {o : SectionD.BinarySourceAssembly.Output} (d : WSelectedLayout x o) (a b : Nat) (i : Fin 3) :=
  glueMask (canonicalInput x d.part) (wRecord x d.part d.loc a) (wRecord x d.part d.loc b) ((d.order a).inverse.index i)

def wContactBoth {x : W} {o : SectionD.BinarySourceAssembly.Output} (d : WSelectedLayout x o)
    (X L : Nat → Triangle Rat) (a b : Nat) : Prop :=
  let Y := wPhysicalDevelopment d L X
  ContactGlued (Y a) (Y b) (wPhysicalMark d a b) ∧ ContactGlued (Y b) (Y a) (wPhysicalMark d b a)

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_selected_mark
#print axioms ConvexUnfolding.SectionJ.Canonical.w_selected_developed_corners
