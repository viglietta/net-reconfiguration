module

public import ConvexUnfolding.Nets.Unfoldings.RowPullback
public import ConvexUnfolding.Nets.Fibers.CutPerm

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Signed local frames orient each physical guard in the positive template order.
The same reflection acts on the field, on its finite development, and on every
barycentric row. Common interiors pull back through both rigid frame changes.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.AffineNormalization ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionI.TheoremT

def h1Signed (s : Rat) (p : Point Rat) : Point Rat := (p.1,s*p.2)

theorem h1_signed_sub (s : Rat) (a b : Point Rat) :
    sub (h1Signed s a) (h1Signed s b)=h1Signed s (sub a b) := by
  apply Prod.ext <;> unfold h1Signed sub <;> grind

theorem h1_signed_det (s : Rat) (a b : Point Rat) :
    det (h1Signed s a) (h1Signed s b)=s*det a b := by unfold h1Signed det; grind

theorem h1_signed_carry (s : Rat) (t : Triangle Rat) (w : Rat × Rat × Rat) :
    carry (mapTriangle (h1Signed s) t) w=h1Signed s (carry t w) := by
  apply Prod.ext <;> unfold h1Signed carry combination mapTriangle <;> grind

theorem h1_signed_orient (s : Rat) (a b c : Point Rat) :
    orient (h1Signed s a) (h1Signed s b) (h1Signed s c)=s*orient a b c := by
  unfold h1Signed orient; grind

theorem h1_signed_corT (s : Rat) (hs : s=1 ∨ s= -1) (F : Nat) (X Lay : Nat → Triangle Rat)
    (V : Nat → Fin 3 → Point Rat) (Adm : Rat × Rat × Rat → Prop) (C Γ : Rat)
    (h : CorTF F X Lay V Adm C Γ) :
    CorTF F (fun i => mapTriangle (h1Signed s) (X i)) (fun i => mapTriangle (h1Signed s) (Lay i))
      (fun i k => h1Signed s (V i k)) Adm C Γ := by
  have d0 (q : Nat → Triangle Rat) (f g : Nat) (a b c : Rat × Rat × Rat) :
      Dval (fun i => mapTriangle (h1Signed s) (q i)) f g a b c=s*Dval q f g a b c := by
    simp only [Dval,h1_signed_carry,h1_signed_sub,h1_signed_det]
  have d1 (f g : Nat) (a b c : Rat × Rat × Rat) :
      D1val (fun i => mapTriangle (h1Signed s) (Lay i)) (fun i k => h1Signed s (V i k)) f g a b c =
        s*D1val Lay V f g a b c := by
    have ht (i : Nat) : cornerTri (fun i k => h1Signed s (V i k)) i =
        mapTriangle (h1Signed s) (cornerTri V i) := rfl
    simp only [D1val,ht,h1_signed_carry,h1_signed_sub,h1_signed_det,Rat.mul_add]
  constructor
  · intro f g a b c hf hg ha hb hc hrow
    rw [d0] at hrow ⊢
    rcases hs with rfl|rfl
    · simpa using h.1 f g a b c hf hg ha hb hc (by simpa only [Rat.neg_mul,Rat.one_mul] using hrow)
    · have hx := h.1 f g b a c hf hg hb ha hc (by rw [Dval_swap_weights]; simpa only [Rat.neg_mul,Rat.one_mul] using hrow)
      rw [Dval_swap_weights] at hx
      simpa only [Rat.neg_mul,Rat.one_mul] using hx
  · intro f g a b c hf hg ha hb hc hz hrow
    rw [d0] at hz ⊢
    rw [d1] at hrow
    rcases hs with rfl|rfl
    · simpa using h.2 f g a b c hf hg ha hb hc (by simpa only [Rat.neg_mul,Rat.one_mul] using hz) (by simpa only [Rat.neg_mul,Rat.one_mul] using hrow)
    · have hx := h.2 f g b a c hf hg hb ha hc (by rw [Dval_swap_weights]; simpa only [Rat.neg_mul,Rat.one_mul] using hz)
          (by rw [D1val_swap_weights]; simpa only [Rat.neg_mul,Rat.one_mul] using hrow)
      rw [Dval_swap_weights] at hx
      simpa only [Rat.neg_mul,Rat.one_mul] using hx

theorem h1_overlap_preimage (F : Nat) (X : Nat → Triangle Rat) (A : Point Rat → Point Rat)
    (hA : PreservesCombinations A) (hinj : ∀ x y, A x=A y → x=y)
    (h : OverlapWitness F (fun i => mapTriangle A (X i))) : OverlapWitness F X := by
  obtain ⟨i,j,z,hi,hj,hne,hf,hg⟩ := h
  obtain ⟨p,hp,ep⟩ := (interior_map A hA _ _).mp hf
  obtain ⟨q,hq,eq⟩ := (interior_map A hA _ _).mp hg
  exact ⟨i,j,p,hi,hj,hne,hp,(hinj p q (ep.trans eq.symm)).symm ▸ hq⟩

theorem h1_signed_overlap (F : Nat) (X : Nat → Triangle Rat) (s : Rat) (hs : s=1 ∨ s= -1)
    (h : OverlapWitness F (fun i => mapTriangle (h1Signed s) (X i))) : OverlapWitness F X := by
  apply h1_overlap_preimage F X (h1Signed s) _ _ h
  · intro q a b c _
    exact (h1_signed_carry s q (a,b,c)).symm
  · intro x y he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    change x.1=y.1 at hx
    change s*x.2=s*y.2 at hy
    exact Prod.ext hx (by rcases hs with rfl|rfl <;> grind only)

theorem h1_inverse_overlap (F : Nat) (X : Nat → Triangle Rat) (s t : Triangle Rat)
    (hd : Nondegenerate s) (hg : RootGram s t)
    (h : OverlapWitness F (inverseLayout s t X)) : OverlapWitness F X := by
  apply h1_overlap_preimage F X (inversePoint s t) _ _ h
  · intro q a b c hs
    exact (carry_inversePoint s t q (a,b,c) hs).symm
  · intro x y he
    have he' := congrArg (fun v => sub v (inversePoint s t y)) he
    rw [inversePoint_difference,inversePoint_difference] at he'
    have hm := pullVector_dot s t hd hg (sub x y) (sub x y)
    rw [he'] at hm
    change x=y
    apply (sub_zero_iff x y).mp
    apply (sq_zero_iff _).mp
    change dot (sub x y) (sub x y)=0
    rw [←hm]
    unfold pullVector sub dot
    grind

end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_signed_corT
#print axioms ConvexUnfolding.SectionJ.Registered.h1_inverse_overlap
