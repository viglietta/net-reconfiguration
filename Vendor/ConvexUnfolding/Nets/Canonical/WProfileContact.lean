module

public import ConvexUnfolding.Nets.Canonical.WRecordValues
public import ConvexUnfolding.Nets.Canonical.WEdgeCertificate
public import ConvexUnfolding.Nets.Canonical.WTwoSidedContact
public import ConvexUnfolding.Nets.Canonical.WCarriedCertificate

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The actual strong contact for each ordinary W core profile

The numeric profile refers only to its own source table and the tabulated
corner equivalences. All surviving equalities are checked against the
original strong checker's two glue masks, in the actual development.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.SectionI.PropW.BindData ConvexUnfolding.SectionI.Strong.ClosedContact
open ConvexUnfolding.SectionI.Strong.StrongTreeChecker

noncomputable section

def wEdgeVector (Q : Nat → Nat → Point Rat) (a b tag : Nat) : Point Rat :=
  let f := if tag/6=0 then a else b
  let k := tag/2%3
  smul (if tag%2=0 then 1 else -1) (sub (Q f ((k+1)%3)) (Q f k))

theorem w_axis_side (Y : Nat → Triangle Rat) (a b tag : Nat) (i j : Fin 3) :
    side (wEdgeVector (wNatPosition Y) a b tag) (corner (Y a) i) (corner (Y b) j)=
      wAxisValue (wNatPosition Y) a b tag i.val j.val := by
  simp only [wEdgeVector,wAxisValue,wNatPosition,w_finite_corner,side,smul,det,pdet,sub]
  grind

private theorem w_class_mate (rep : Nat → Nat → Nat) (a i b : Nat) (h : wMate rep a i b=true) :
    ∃ j : Fin 3, rep a i=rep b j.val := by
  obtain ⟨j,hj,he⟩ := List.any_eq_true.mp h
  exact ⟨⟨j,List.mem_range.mp hj⟩,beq_iff_eq.mp he⟩

theorem w_profile_side_contact (E : Point Rat) (Y : Nat → Triangle Rat) (M N : Fin 3 → Bool)
    (rep : Nat → Nat → Nat) (a b code : Nat)
    (cell : ∀ i j : Fin 3, 0<side E (corner (Y a) i) (corner (Y b) j) ∨
      (side E (corner (Y a) i) (corner (Y b) j)=0 ∧
        (if code/16%2=0 then wMate rep a i.val b else wMate rep b j.val a)=true))
    (hm : ∀ i j : Fin 3, rep a i.val=rep b j.val →
      M i=true ∧ N j=true ∧ corner (Y a) i=corner (Y b) j) :
    ContactGlued (Y a) (Y b) M ∧ ContactGlued (Y b) (Y a) N := by
  apply w_two_sided_contact E (Y a) (Y b) M N (fun i j => rep a i.val=rep b j.val) hm
  · intro i j
    rcases cell i j with h|h
    · exact Rat.le_of_lt h
    · rw [h.1]
      exact Rat.le_refl
  · by_cases h : code/16%2=0
    · apply Or.inl
      intro i j e
      have hz := cell i j
      rw [e] at hz
      exact w_class_mate rep a i.val b (by simpa only [h,ite_true] using (hz.resolve_left (by decide)).2)
    · apply Or.inr
      intro i j e
      have hz := cell i j
      rw [e] at hz
      obtain ⟨k,hk⟩ := w_class_mate rep b j.val a (by simpa only [h,ite_false] using (hz.resolve_left (by decide)).2)
      exact ⟨k,hk.symm⟩

theorem w_profile_contact (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (d : WSelectedLayout x o)
    (X L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat) (hX : Unfolding (canonicalInput x d.part) X)
    (hL : SectionJ.Fib.RefTreeGeometry (canonicalInput x d.part) (viewPoint x (canonicalA x d.part) (canonicalG x) o) L)
    (hU : FirstOrderField (canonicalInput x d.part).length (DeterministicTreeChecker.parent (canonicalInput x d.part))
      (DeterministicTreeChecker.left (canonicalInput x d.part)) (DeterministicTreeChecker.right (canonicalInput x d.part))
      L (viewHeight x (canonicalA x d.part) (canonicalG x) o) U)
    (C Γ : Rat) (hc : CorTF (canonicalInput x d.part).length X L U (AdmW 4) C Γ)
    (hC : C<1/((denB:Rat)*denB)) (hΓ : Γ<rowMargin (srcT x)/2)
    (rep : Nat → Nat → Nat) (he : d.steps.all (wClassStep rep)=true) (lookup : Nat → Nat) (m : Nat)
    (hr : ∀ r, r<m → rowMargin (srcT x)/2<rowC d.fc (fieldAt d.fc d.steps (wSelectedHeight x o)) (lookup r))
    (a b code : Nat) (ha : a<d.n) (hb : b<d.n) (na : a<2048) (nb : b<2048) (ht : code%16<12)
    (hp : (List.range 3).all (fun i => (List.range 3).all (fun j => wProfileCell d.fc rep lookup m a b code i j))=true) :
    wContactBoth d X L a b := by
  let Y := wPhysicalDevelopment d L X
  let Q := wNatPosition Y
  let tag := code%16
  let E := wEdgeVector Q a b tag
  have hg (f h : Nat) (hf : f=a ∨ f=b) (hh : h=a ∨ h=b) (k l : Nat) (hk : k<3) (hl : l<3)
      (hm : rep f k=rep h l) : Q f k=Q h l := by
    exact w_selected_developed_corners x src hx o d rep he X L hX f k h l
      (hf.elim (fun e => by simpa only [e] using ha) (fun e => by simpa only [e] using hb))
      (hh.elim (fun e => by simpa only [e] using ha) (fun e => by simpa only [e] using hb)) hk hl hm
  have cell (i j : Fin 3) : 0<side E (corner (Y a) i) (corner (Y b) j) ∨
      (side E (corner (Y a) i) (corner (Y b) j)=0 ∧ (if code/16%2=0 then wMate rep a i.val b else wMate rep b j.val a)=true) := by
    rw [show side E (corner (Y a) i) (corner (Y b) j)=wAxisValue Q a b tag i.val j.val from w_axis_side Y a b tag i j]
    apply w_cell_sound d.fc Q rep lookup m a b code i.val j.val i.isLt j.isLt hg
    · exact fun h => w_edge_certified x src hx o d X L U hL hU C Γ hc hC hΓ a b i.val j.val tag
        ha hb na nb i.isLt j.isLt ht (Or.inl h)
    · intro r h e hz
      have hrow := hr r h
      rw [e] at hrow
      exact w_edge_certified x src hx o d X L U hL hU C Γ hc hC hΓ a b i.val j.val tag ha hb na nb i.isLt j.isLt ht
        (Or.inr ⟨hz,hrow⟩)
    · exact List.all_eq_true.mp (List.all_eq_true.mp hp _ (List.mem_range.mpr i.isLt)) _ (List.mem_range.mpr j.isLt)
  apply w_profile_side_contact E Y _ _ rep a b code
  · exact cell
  · intro i j h
    have e := w_selected_developed_corners x src hx o d rep he X L hX a i.val b j.val ha hb i.isLt j.isLt h
    have h0 := w_selected_mark x src hx o d rep he a i.val b j.val ha hb i.isLt j.isLt h
    have h1 := w_selected_mark x src hx o d rep he b j.val a i.val hb ha j.isLt i.isLt h.symm
    simp only [w_finite_corner] at h0 h1 e
    exact ⟨h0,h1,e⟩

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_profile_contact
