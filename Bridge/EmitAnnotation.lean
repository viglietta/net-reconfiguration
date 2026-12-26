import Bridge.EmitForm
import Bridge.EmitBits
import ConvexUnfolding.Nets.Body.FixedInduction

namespace Bridge.Emit.Fixed
open Complexity ConvexUnfolding GateInit
open SectionC DividedDifference ExprSafety LiteralStellarBirth
open AnalyticCircuit AnnotatedFiniteFamily
open SectionI Reg2
open SectionI.Reg (ratWord ratWord_represents)
open SectionC.CircuitBounds SectionC.DyadicBounds

def Reads (e : Input → Expr) (m : Word → Word) :=
  ∀ i a, annotate (e i) = some a → m (word i) = annW a

private theorem negAt (e : Expr) (a : Annotation) (h : annotate (.neg e) = some a) :
    ∃ b, annotate e = some b ∧ a = b.neg := by
  rw [annotate] at h
  obtain ⟨b,eq,r⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨b,eq,(Option.some.inj r).symm⟩

private theorem addAt (e f : Expr) (a : Annotation) (h : annotate (.add e f) = some a) :
    ∃ b c, annotate e = some b ∧ annotate f = some c ∧ a = b.add c := by
  rw [annotate] at h
  obtain ⟨b,eq,r⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,ec,r⟩ := Option.bind_eq_some_iff.mp r
  exact ⟨b,c,eq,ec,(Option.some.inj r).symm⟩

private theorem mulAt (e f : Expr) (a : Annotation) (h : annotate (.mul e f) = some a) :
    ∃ b c, annotate e = some b ∧ annotate f = some c ∧ a = b.mul c := by
  rw [annotate] at h
  obtain ⟨b,eq,r⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,ec,r⟩ := Option.bind_eq_some_iff.mp r
  exact ⟨b,c,eq,ec,(Option.some.inj r).symm⟩

private theorem invAt (e : Expr) (a : Annotation) (h : annotate (.inv e) = some a) :
    ∃ b, annotate e = some b ∧ a = b.inv := by
  rw [annotate] at h
  obtain ⟨b,eq,r⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨b,eq,?_⟩
  split at r
  · contradiction
  exact (Option.some.inj r).symm

theorem Form.annotation {e : Input → Expr} (h : Form e) : ∃ m, PolyTime m ∧ Reads e m := by
  induction h with
  | leaf q =>
    refine ⟨_,polyTime_comp (g:=annConstW) annConstW_polyTime q.poly,?_⟩
    intro i a eq
    rw [annotate,Option.some.injEq] at eq
    simp only [← eq,q.spec,annConstW_spec (ratWord_represents _)]
  | param =>
    refine ⟨_,const_poly (annW Annotation.parameter),?_⟩
    intro i a eq
    rw [annotate,Option.some.injEq] at eq
    rw [eq]
  | neg _ ih =>
    obtain ⟨m,p,s⟩ := ih
    refine ⟨_,polyTime_comp (g:=annNegW) annNegW_polyTime p,?_⟩
    intro i a eq
    obtain ⟨b,eb,rfl⟩ := negAt _ _ eq
    simp only [s i b eb,annNegW_spec]
  | plus _ _ ih jh =>
    obtain ⟨m,p,s⟩ := ih
    obtain ⟨n,r,u⟩ := jh
    refine ⟨_,polyTime_comp (g:=annAddW) annAddW_polyTime (pair_poly p r),?_⟩
    intro i a eq
    obtain ⟨b,c,eb,ec,rfl⟩ := addAt _ _ _ eq
    simp only [s i b eb,u i c ec,annAddW_spec]
  | times _ _ ih jh =>
    obtain ⟨m,p,s⟩ := ih
    obtain ⟨n,r,u⟩ := jh
    refine ⟨_,polyTime_comp (g:=annMulW) annMulW_polyTime (pair_poly p r),?_⟩
    intro i a eq
    obtain ⟨b,c,eb,ec,rfl⟩ := mulAt _ _ _ eq
    simp only [s i b eb,u i c ec,annMulW_spec]
  | recip _ ih =>
    obtain ⟨m,p,s⟩ := ih
    refine ⟨_,polyTime_comp (g:=annInvW) annInvW_polyTime p,?_⟩
    intro i a eq
    obtain ⟨b,eb,rfl⟩ := invAt _ _ eq
    simp only [s i b eb,annInvW_spec]

private theorem mBound (q : Rat) : (magnitudeExponent q).getD 0 ≤ (ratWord q).length + 1 := by
  have h := ratBound q
  rw [Con.ratBits] at h
  rw [magnitudeExponent_eq]
  split <;> simp only [Option.getD_none,Option.getD_some] <;> omega

theorem reciprocal_le (q : Rat) : reciprocalExponent q ≤ (ratWord q).length + 1 := by
  have h := ratBound q
  rw [Con.ratBits] at h
  rw [reciprocalExponent_eq]
  omega

theorem Form.capacity {e : Input → Expr} (h : Form e) :
    ∃ B, PolyTime B ∧ ∀ i a, annotate (e i) = some a → Con.UB a (B (word i)).length := by
  induction h with
  | leaf q =>
    refine ⟨_,cat_poly q.poly (const_poly [true]),?_⟩
    intro i a eq
    rw [annotate,Option.some.injEq] at eq
    rw [← eq,q.spec,List.length_append]
    exact Con.ub_mono (Con.ub_const _) (mBound _)
  | param =>
    refine ⟨_,const_poly [],?_⟩
    intro i a eq
    rw [annotate,Option.some.injEq] at eq
    rw [← eq]
    exact ⟨Nat.le_refl _,Nat.le_refl _,trivial,Nat.le_refl _⟩
  | neg _ ih =>
    obtain ⟨m,p,s⟩ := ih
    refine ⟨m,p,?_⟩
    intro i a eq
    obtain ⟨b,eb,rfl⟩ := negAt _ _ eq
    exact s i b eb
  | plus _ _ ih jh =>
    obtain ⟨m,p,s⟩ := ih
    obtain ⟨n,r,u⟩ := jh
    refine ⟨_,cat_poly (cat_poly p r) (const_poly [true]),?_⟩
    intro i a eq
    obtain ⟨b,c,eb,ec,rfl⟩ := addAt _ _ _ eq
    rw [List.length_append,List.length_append]
    exact Con.ub_add (s i b eb) (u i c ec)
  | times _ _ ih jh =>
    obtain ⟨m,p,s⟩ := ih
    obtain ⟨n,r,u⟩ := jh
    refine ⟨_,cat_poly (cat_poly p r) (const_poly [true,true,true]),?_⟩
    intro i a eq
    obtain ⟨b,c,eb,ec,rfl⟩ := mulAt _ _ _ eq
    rw [List.length_append,List.length_append]
    exact Con.ub_mul (s i b eb) (u i c ec)
  | recip he ih =>
    obtain ⟨m,p,s⟩ := ih
    obtain ⟨n,r,u⟩ := he.annotation
    have len := polyTime_comp (g:=pJv) pJv_polyTime r
    refine ⟨_,cat_poly (cat_poly (cat_poly p p) (cat_poly (cat_poly len len) len))
      (const_poly (ones 8)),?_⟩
    intro i a eq
    obtain ⟨b,eb,rfl⟩ := invAt _ _ eq
    simp only [List.length_append,ones_length,u i b eb,pJv_annW]
    exact Con.ub_mono (Con.ub_inv (s i b eb) (reciprocal_le _)) (by omega)

end Bridge.Emit.Fixed
