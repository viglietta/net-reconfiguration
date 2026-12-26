module

public import ConvexUnfolding.Nets.Tables.FieldPhase
public import ConvexUnfolding.Nets.TheoremT.SourceRowBounds

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Uniqueness of the inherited exterior field propagation

Two coefficients for the same face agreeing at two distinct hinge points are
equal. Induction over the inherited propagation parent chains therefore binds
any glued field with the same root phase to the literal propagated values.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionJ.Registered

def shifted (ff phi : Rat × Q2) : Rat × Q2 := (ff.1+phi.1,add2 ff.2 phi.2)

theorem shifted_zero (phi : Rat × Q2) : shifted (0,(0,0)) phi=phi := by
  apply Prod.ext
  · simp only [shifted,Rat.zero_add]
  · apply Prod.ext <;> simp only [shifted,add2,Rat.zero_add]

theorem fieldAt_parameters_unique (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (q : Nat) (ff fg : Rat × Q2) (pa pb : Q2)
    (he : dot2 (sub2 pb pa) (sub2 pb pa)≠0)
    (ha : fieldAt P H N L q ff pa=fieldAt P H N L q fg pa)
    (hb : fieldAt P H N L q ff pb=fieldAt P H N L q fg pb) : ff=fg := by
  have hax := congrArg Prod.fst ha
  have hay := congrArg Prod.snd ha
  have hbx := congrArg Prod.fst hb
  have hby := congrArg Prod.snd hb
  simp only [fieldAt,add2,scale2,J2] at hax hay hbx hby
  have hom : ff.1=fg.1 := by
    by_cases hne : ff.1=fg.1
    · exact hne
    · have hx : pb.1=pa.1 := by grind
      have hy : pb.2=pa.2 := by grind
      exact False.elim (he (by simp only [dot2,sub2,hx,hy,Rat.sub_self,Rat.zero_mul,Rat.add_zero]))
  apply Prod.ext hom
  apply Prod.ext <;> grind

theorem shifted_field_hinge (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (f g : Nat) (ff fg phi : Rat × Q2) (p : Q2)
    (h : fieldAt P H N L g fg p=fieldAt P H N L f ff p) :
    fieldAt P H N L g (shifted fg phi) p=fieldAt P H N L f (shifted ff phi) p :=
  fieldAt_common_shift P H N L f g ff fg phi.1 phi.2 p h

theorem ptree_coefficients_unique (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (sel : List (Nat × Nat × (Nat × Nat))) (root : Nat)
    (fs : List (Option (Rat × Q2))) (hbase : fs.getD root none=some (0,(0,0)))
    (A : Nat → Rat × Q2) (phi : Rat × Q2) (hroot : A root=phi)
    (hgeom : ∀ f g a b, (g,a,b)∈adjOf sel f →
      dot2 (sub2 (lP P N L b) (lP P N L a)) (sub2 (lP P N L b) (lP P N L a))≠0 ∧
      dot2 (sub2 (capG P H N L f) (capG P H N L g)) (sub2 (lP P N L b) (lP P N L a))=0)
    (hglue : ∀ f g a b, (g,a,b)∈adjOf sel f →
      fieldAt P H N L g (A g) (lP P N L a)=fieldAt P H N L f (A f) (lP P N L a) ∧
      fieldAt P H N L g (A g) (lP P N L b)=fieldAt P H N L f (A f) (lP P N L b))
    (q : Nat) (hq : PTree P H N L sel root fs q) :
    ∀ ff, fs.getD q none=some ff → A q=shifted ff phi := by
  induction hq with
  | base =>
    intro ff hff
    have he : ff=(0,(0,0)) := Option.some.inj (hff.symm.trans hbase)
    rw [he,shifted_zero,hroot]
  | @step f g a b ff fg _ hadj hff hfg hn ih =>
    intro qq hqq
    have he : qq=fg := Option.some.inj (hqq.symm.trans hfg)
    subst qq
    obtain ⟨hs,hc⟩ := hgeom f g a b hadj
    obtain ⟨ha,hb⟩ := hglue f g a b hadj
    apply fieldAt_parameters_unique P H N L g (A g) (shifted fg phi) (lP P N L a) (lP P N L b) hs
    · calc
        fieldAt P H N L g (A g) (lP P N L a)=fieldAt P H N L f (A f) (lP P N L a) := ha
        _=fieldAt P H N L f (shifted ff phi) (lP P N L a) := by rw [ih ff hff]
        _=fieldAt P H N L g (shifted fg phi) (lP P N L a) :=
          (shifted_field_hinge P H N L f g ff fg phi _ hn.1).symm
    · calc
        fieldAt P H N L g (A g) (lP P N L b)=fieldAt P H N L f (A f) (lP P N L b) := hb
        _=fieldAt P H N L f (shifted ff phi) (lP P N L b) := by rw [ih ff hff]
        _=fieldAt P H N L g (shifted fg phi) (lP P N L b) :=
          (shifted_field_hinge P H N L f g ff fg phi _ (hn.2 hc hs)).symm

theorem propagate_coefficients_unique (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (sel : List (Nat × Nat × (Nat × Nat))) (root : Nat)
    (hsel : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797) (hr : root<1797)
    (A : Nat → Rat × Q2) (phi : Rat × Q2) (hroot : A root=phi)
    (hgeom : ∀ f g a b, (g,a,b)∈adjOf sel f →
      dot2 (sub2 (lP P N L b) (lP P N L a)) (sub2 (lP P N L b) (lP P N L a))≠0 ∧
      dot2 (sub2 (capG P H N L f) (capG P H N L g)) (sub2 (lP P N L b) (lP P N L a))=0)
    (hglue : ∀ f g a b, (g,a,b)∈adjOf sel f →
      fieldAt P H N L g (A g) (lP P N L a)=fieldAt P H N L f (A f) (lP P N L a) ∧
      fieldAt P H N L g (A g) (lP P N L b)=fieldAt P H N L f (A f) (lP P N L b))
    (q : Nat) (ff : Rat × Q2) (hf : (propagate P H N L sel root).getD q none=some ff) :
    A q=shifted ff phi := by
  have ht := propagate_ptree P H N L sel root hsel hr q (by rw [hf]; rfl)
  exact ptree_coefficients_unique P H N L sel root _ (propagate_closed P H N L sel root hsel hr).1
    A phi hroot hgeom hglue q ht ff hf

/-- The two-point root condition is often the literal port gluing statement. -/
theorem root_coefficients_of_port (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (q : Nat) (ff phi : Rat × Q2) (pa pb : Q2)
    (he : dot2 (sub2 pb pa) (sub2 pb pa)≠0)
    (hcs : capS P H N L q pb=capS P H N L q pa)
    (ha : fieldAt P H N L q ff pa=phaseAt phi pa)
    (hb : fieldAt P H N L q ff pb=phaseAt phi pb) :
    ff=(phi.1,sub2 phi.2 (capS P H N L q pa)) := by
  apply fieldAt_parameters_unique P H N L q ff _ pa pb he
  · rw [ha]
    apply Prod.ext <;> simp only [fieldAt,phaseAt,add2,sub2,scale2] <;> grind
  · rw [hb]
    apply Prod.ext <;> simp only [fieldAt,phaseAt,hcs,add2,sub2,scale2] <;> grind

#print axioms fieldAt_parameters_unique
#print axioms propagate_coefficients_unique
#print axioms root_coefficients_of_port
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
