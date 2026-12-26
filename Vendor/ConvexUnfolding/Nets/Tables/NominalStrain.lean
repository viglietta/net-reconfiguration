module

public import ConvexUnfolding.Nets.Tables.NominalHinge
public import ConvexUnfolding.Nets.TheoremT.Statement
public import ConvexUnfolding.Nets.Canonical.PerturbAlgebra

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Actual nominal corner values satisfy the height strain equation

The statement is uniform in every field coefficient: the translation and
rotation disappear from the edge strain. Actual nominal corner values thus
have zero-dilation height strain on all exterior faces of a decoded layout.
Full-tree source-phase extension is a separate obligation.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

/-- The symmetric rank-one strain is unaffected by the Killing part. -/
theorem affine_field_strain (g : Q2) (om : Rat) (tr p q : Q2) :
    2*dot2 (sub2 q p)
      (sub2 (add2 (strain g q) (killing om tr q)) (add2 (strain g p) (killing om tr p)))=
      dot2 g (sub2 q p)*dot2 g (sub2 q p) := by
  simp only [strain,killing,add2,sub2,scale2,dot2,J2]
  grind

theorem fieldAt_strain (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (q : Nat) (ff : Rat × Q2) (p r : Q2) :
    2*dot2 (sub2 r p) (sub2 (fieldAt P H N L q ff r) (fieldAt P H N L q ff p))=
      dot2 (capG P H N L q) (sub2 r p)*dot2 (capG P H N L q) (sub2 r p) :=
  affine_field_strain (capG P H N L q) ff.1 ff.2 p r

theorem triList_getD_corner (t : Nat × Nat × Nat) (k : Nat) (hk : k<3) :
    (triList t).getD k 0=HGT.corner t k := by
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> rfl

/-- Exact edge strain of the actual nominal values, with natural corner indices. -/
theorem nominalValue_strain (P : Nat → Q2) (H : Nat → Rat) (nu : Rat) (O : Q2)
    (N : Nat) (e : List Bool) (hP : FootprintAt P N) (hd : decode N e=true)
    (q : Nat) (hq : q<1797) (k l : Nat) (hk : k<3) (hl : l<3) :
    2*dot2
      (sub2 (lP P N (layoutOf P N e) (HGT.corner (lface (layoutOf P N e) q) l))
        (lP P N (layoutOf P N e) (HGT.corner (lface (layoutOf P N e) q) k)))
      (sub2 (nominalValue P H nu O N e q l) (nominalValue P H nu O N e q k))=
      (lH H N (layoutOf P N e) (HGT.corner (lface (layoutOf P N e) q) l)-
        lH H N (layoutOf P N e) (HGT.corner (lface (layoutOf P N e) q) k))*
      (lH H N (layoutOf P N e) (HGT.corner (lface (layoutOf P N e) q) l)-
        lH H N (layoutOf P N e) (HGT.corner (lface (layoutOf P N e) q) k)) := by
  have hg := gradient_dot_corners (lP P N (layoutOf P N e)) (lH H N (layoutOf P N e))
    (lface (layoutOf P N e) q) (layout_det_ne P N e hP hd q hq) k l hk hl
  rw [← valueOf_eq_nominal]
  unfold valueOf
  rw [triList_getD_corner _ k hk,triList_getD_corner _ l hl,fieldAt_strain]
  change dot2 (gradient _ _ _) _*dot2 (gradient _ _ _) _=_
  rw [hg]

/-- The triangles in the actual exterior layout, as Theorem T triangles. -/
def nominalLayout (P : Nat → Q2) (N : Nat) (e : List Bool) (q : Nat) :
    ConvexUnfolding.TriangleSemantics.Triangle Rat :=
  let L := layoutOf P N e
  let t := lface L q
  ⟨lP P N L t.1,lP P N L t.2.1,lP P N L t.2.2⟩

def nominalHeight (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (q : Nat) (k : Fin 3) : Rat :=
  lH H N (layoutOf P N e) (HGT.corner (lface (layoutOf P N e) q) k.val)

def nominalCorners (P : Nat → Q2) (H : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat)
    (e : List Bool) (q : Nat) (k : Fin 3) : Q2 := nominalValue P H nu O N e q k.val

theorem nominalLayout_corner (P : Nat → Q2) (N : Nat) (e : List Bool) (q : Nat) (k : Fin 3) :
    ConvexUnfolding.RationalTreeDevelopment.corner (nominalLayout P N e q) k=
      lP P N (layoutOf P N e) (HGT.corner (lface (layoutOf P N e) q) k.val) := by
  obtain ⟨k,hk⟩ := k
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> rfl

/-- The exact `FieldStrain` interface for actual nominal exterior values. -/
theorem nominalCorners_strain (P : Nat → Q2) (H : Nat → Rat) (nu : Rat) (O : Q2)
    (N : Nat) (e : List Bool) (hP : FootprintAt P N) (hd : decode N e=true) :
    TheoremT.FieldStrain 1797 (nominalLayout P N e) (nominalHeight P H N e) 0
      (nominalCorners P H nu O N e) := by
  intro q hq k l
  rw [nominalLayout_corner,nominalLayout_corner]
  change 2*dot2 _ (sub2 (nominalValue P H nu O N e q l.val) (nominalValue P H nu O N e q k.val))+
    0*_= _
  rw [Rat.zero_mul,Rat.add_zero]
  exact nominalValue_strain P H nu O N e hP hd q hq k.val l.val k.isLt l.isLt

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.nominalValue_strain
#print axioms ConvexUnfolding.SectionJ.Registered.nominalCorners_strain
