module

public import ConvexUnfolding.Nets.Canonical.ViewExpansion
public import ConvexUnfolding.Nets.Canonical.CanonicalViews
public import ConvexUnfolding.Nets.Fibers.StrainDecomposition
public import ConvexUnfolding.Nets.PropW.FieldAlg

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The W recurrence on the actual field of a canonical view

The three edge strains of an ordered triangle imply the signed W step on
its actual corner values. This works for both triangle orientations. The
canonical-view specialization uses the same field as the Corollary T error
estimate and the height of each actual traversal record.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionI.H1Cert.Hub ConvexUnfolding.SectionJ.TheoremT

/-- The signed W equation at one ordered face, with the incoming edge `a,b`. -/
def ViewFieldStep (t : Triangle Rat) (H : Fin 3 → Rat) (U : Fin 3 → Point Rat) : Prop :=
  let u := sub t.b t.a
  let v := sub t.c t.a
  let d := pdet u v
  fstep (footRatio u v d) (firstRatio u v (H 1-H 0) (H 2-H 0) d) u (U 0) (U 1)=U 2

/-- The strain equations imply the step for arbitrary values at the root hinge. -/
theorem viewFieldStep_of_strain (t : Triangle Rat) (H : Fin 3 → Rat)
    (U : Fin 3 → Point Rat) (hn : Nondegenerate t)
    (hs : ∀ k l, 2*dot (sub (corner t l) (corner t k)) (sub (U l) (U k))=
      (H l-H k)*(H l-H k)) : ViewFieldStep t H U := by
  let u := sub t.b t.a
  let v := sub t.c t.a
  let g := gradOf u v (H 1-H 0) (H 2-H 0) (pdet u v)
  have hd : pdet u v≠0 := hn
  have hu : psq u≠0 := hinge_length_nonzero t.a t.b t.c hn
  have hg0 (k : Fin 3) : dot g (sub (corner t k) t.a)=H k-H 0 := by
    rcases SectionI.Fib.CP.fin3 k with rfl|rfl|rfl
    · change dot g (sub t.a t.a)=H 0-H 0
      simp only [dot,sub]
      grind
    · exact grad_dot_u u v (H 1-H 0) (H 2-H 0) hd
    · exact grad_dot_v u v (H 1-H 0) (H 2-H 0) hd
  have hg (k l : Fin 3) : dot g (sub (corner t l) (corner t k))=H l-H k := by
    have hk := hg0 k
    have hl := hg0 l
    simp only [dot,sub] at hk hl ⊢
    grind
  let w := SectionJ.Fib.strainRotation t U g
  let α : Point Rat := (0,w)
  let β := sub (U 0) (affForm g α (0,0) t.a)
  have hrep (k : Fin 3) : affForm g α β (corner t k)=U k := by
    have h := SectionJ.Fib.face_strain_difference t U H g hn hs hg 0 k
    change sub (U k) (U 0)=add (smul (dot g (sub (corner t k) t.a)/2) g)
      (smul w (J (sub (corner t k) t.a))) at h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply Prod.ext <;>
      simp only [β,α,affForm,caff,pdot,dot,add,smul,sub,cmul,hinge,J] at hx hy ⊢ <;> grind
  have h := fstep_affForm t.a t.b t.c (H 0) (H 1) (H 2) α β hu hd
  change fstep (footRatio u v (pdet u v)) (firstRatio u v (H 1-H 0) (H 2-H 0) (pdet u v))
    u (affForm g α β (corner t 0)) (affForm g α β (corner t 1))=affForm g α β (corner t 2) at h
  rw [hrep 0,hrep 1,hrep 2] at h
  exact h

/-- The two canonical assembly views admit their actual Theorem T fields with
    the W step at every record, in the traversal's own corner order. -/
theorem canonical_view_field_steps (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference Ext.coeffHeight x=some o) (part : List Nat) (hp : part∈parts x) :
    let I := canonicalInput x part
    let H := viewHeight x (canonicalA x part) (canonicalG x) o
    let Rr := 16*power (bitLength (1799+2*(schedP Ext.coeffHeight x o).N))
    ∃ (Bod Lay : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat),
      Unfolding I Bod ∧
      SectionJ.Fib.RefTreeGeometry I (viewPoint x (canonicalA x part) (canonicalG x) o) Lay ∧
      FirstOrderField I.length (DeterministicTreeChecker.parent I) (DeterministicTreeChecker.left I)
        (DeterministicTreeChecker.right I) Lay H U ∧
      CorTF I.length Bod Lay U (AdmW 4)
        (SectionI.Fib.CT.C5 Ext.coeffHeight x o 4 Rr (I.length-1)) (SectionI.Fib.CT.G Ext.coeffHeight x o) ∧
      ∀ i, i<I.length → ViewFieldStep (Lay i) (H i) (U i) := by
  intro I H Rr
  have hv := canonical_view_valid x src hx part hp
  obtain ⟨Bod,Lay,U,hB,hL,hU,hCor,_,_,_,_,hSign⟩ := view_reference_full_data x src hx o hr
    (canonicalA x part) (canonicalG x) (canonical_A_inside x src hx part hp) hv.1 hv.2
    (canonical_count x src hx part hp).2.2
  refine ⟨Bod,Lay,U,hB,hL,hU,hCor,?_⟩
  intro i hi
  have hn : Nondegenerate (Lay i) := by
    rcases hSign i hi with h | h
    · exact Rat.ne_of_gt h.2
    · exact Rat.ne_of_lt h.2
  apply viewFieldStep_of_strain (Lay i) (H i) (U i) hn
  intro k l
  simpa only [Rat.zero_mul,Rat.add_zero] using hU.2 i hi k l

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.canonical_view_field_steps
