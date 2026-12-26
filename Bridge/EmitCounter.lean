import Bridge.EmitAnnotation
import ConvexUnfolding.Nets.Registered.Composition

namespace Bridge.Emit.Fixed
open Complexity ConvexUnfolding GateInit
open SectionC DividedDifference ExprSafety LiteralStellarBirth
open AnalyticCircuit AnnotatedFiniteFamily
open SectionI Reg2
open SectionI.Reg (ratWord ratWord_represents)
open SectionC.CircuitBounds

open SectionI.Reg (unaryClampW unaryClampW_spec unaryClampW_polyTime)
open TargetRuntime.BinaryArithmetic (value)

def Counter {A : Type} (f : Input → Option A) (measure : A → Nat) :=
  ∃ m, PolyTime m ∧ ∀ i a, f i = some a → lengthOf m i = measure a

namespace Counter
variable {A B C : Type} {f : Input → Option A} {g : Input → Option B}
  {h : Input → Option C} {p : A → Nat} {q : B → Nat} {r : C → Nat}

theorem zero (z : ∀ i a, f i = some a → p a = 0) : Counter f p := by
  refine ⟨_,const_poly [],?_⟩
  exact fun i a e => (z i a e).symm

theorem pull (a : Counter f p)
    (step : ∀ i c, h i = some c → ∃ x, f i = some x ∧ r c = p x) : Counter h r := by
  obtain ⟨m,pm,sm⟩ := a
  refine ⟨m,pm,?_⟩
  intro i c hc
  obtain ⟨x,hx,eq⟩ := step i c hc
  exact (sm i x hx).trans eq.symm

theorem merge (a : Counter f p) (b : Counter g q)
    (step : ∀ i c, h i = some c → ∃ x y, f i = some x ∧ g i = some y ∧ r c = max (p x) (q y)) :
    Counter h r := by
  obtain ⟨m,pm,sm⟩ := a
  obtain ⟨n,pn,sn⟩ := b
  refine ⟨_,cat_poly pm (drop_poly pn pm),?_⟩
  intro i c hc
  obtain ⟨x,y,hx,hy,eq⟩ := step i c hc
  rw [eq,← sm i x hx,← sn i y hy]
  simp only [lengthOf,List.length_append,List.length_drop]
  omega

end Counter

theorem Form.counter {e : Input → Expr} (h : Form e) {measure : Annotation → Nat}
    {m : Word → Word} (pm : PolyTime m)
    (read : ∀ a, TargetRuntime.BinaryArithmetic.value (m (annW a)) = measure a)
    (bound : ∀ a k, Con.UB a k → measure a ≤ k+(ratWord a.jet.value).length+3) :
    Counter (fun i => annotate (e i)) measure := by
  obtain ⟨v,pv,sv⟩ := h.annotation
  obtain ⟨w,pw,sw⟩ := h.capacity
  have jet := polyTime_comp (g:=pJv) pJv_polyTime pv
  have cap := cat_poly (cat_poly pw jet) (const_poly (ones 3))
  refine ⟨_,polyTime_comp (g:=unaryClampW) unaryClampW_polyTime
    (pair_poly (polyTime_comp (g:=m) pm pv) cap),?_⟩
  intro i a ea
  simp only [lengthOf,unaryClampW_spec,List.length_replicate,List.length_append,
    sv i a ea,pJv_annW,ones_length,read]
  exact Nat.min_eq_left (bound _ _ (sw i a ea))

theorem Form.domain {e : Input → Expr} (h : Form e) :
    Counter (fun i => annotate (e i)) Annotation.domain :=
  h.counter pDm_polyTime domW_spec (fun _ _ h => Nat.le_trans h.2.2.2 (by omega))

theorem Form.error {e : Input → Expr} (h : Form e) :
    Counter (fun i => annotate (e i)) secondExponent :=
  h.counter secondExpW_polyTime secondExpW_spec
    (fun _ _ h => Nat.le_trans (Con.secondExponent_le _ _ h) (by omega))

theorem Form.sign {e : Input → Expr} (h : Form e) :
    Counter (fun i => annotate (e i)) signDomain :=
  h.counter signDomW_polyTime signDomW_spec
    (fun _ _ h => Nat.le_trans (Con.signDomain_le _ _ _ h (reciprocal_le _)) (by omega))

end Bridge.Emit.Fixed
