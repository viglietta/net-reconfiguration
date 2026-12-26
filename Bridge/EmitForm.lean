import Bridge.EmitFixed
import ConvexUnfolding.Nets.Registered.ShadowR

namespace Bridge.Emit.Fixed
open Complexity ConvexUnfolding
open SectionC DividedDifference ExprSafety LiteralStellarBirth
open SectionI.Reg (VExpr facetSlots)
open Calc (Num Vec num add mul div)

inductive Form : (Input → Expr) → Prop where
  | leaf {q : Input → Rat} (h : Num word q) : Form (fun i => Expr.const (q i))
  | param : Form (fun _ => Expr.param)
  | neg {e} : Form e → Form (fun i => Expr.neg (e i))
  | plus {e f} : Form e → Form f → Form (fun i => Expr.add (e i) (f i))
  | times {e f} : Form e → Form f → Form (fun i => Expr.mul (e i) (f i))
  | recip {e} : Form e → Form (fun i => Expr.inv (e i))

theorem Form.fixed (e : Expr) : Form (fun _ => e) := by
  induction e with
  | const q => exact .leaf (num q)
  | param => exact .param
  | neg _ ih => exact .neg ih
  | add _ _ ih jh => exact .plus ih jh
  | mul _ _ ih jh => exact .times ih jh
  | inv _ ih => exact .recip ih

theorem Form.subst (σ : Input → Nat → Expr) (h : ∀ k, Form (fun i => σ i k)) (e : VExpr) :
    Form (fun i => e.subst (σ i)) := by
  induction e with
  | var j => exact h j
  | const q => exact .leaf (num q)
  | param => exact .param
  | neg _ ih => exact .neg ih
  | add _ _ ih jh => exact .plus ih jh
  | mul _ _ ih jh => exact .times ih jh
  | inv _ ih => exact .recip ih

theorem Form.value {e : Input → Expr} (h : Form e) {t : Input → Rat} (s : Num word t) :
    Nonempty (Num word (fun i => PointwiseEvaluation.value (t i) (e i))) := by
  induction h with
  | leaf q => exact ⟨q⟩
  | param => exact ⟨s⟩
  | neg _ ih => obtain ⟨p⟩ := ih; exact ⟨Calc.neg p⟩
  | plus _ _ ih jh => obtain ⟨p⟩ := ih; obtain ⟨q⟩ := jh; exact ⟨add p q⟩
  | times _ _ ih jh => obtain ⟨p⟩ := ih; obtain ⟨q⟩ := jh; exact ⟨mul p q⟩
  | recip _ ih => obtain ⟨p⟩ := ih; exact ⟨div (num 1) p⟩

structure Triple (v : Input → E3) : Prop where
  x : Form (fun i => (v i).x)
  y : Form (fun i => (v i).y)
  z : Form (fun i => (v i).z)

structure Face (v : Input → EFacet) : Prop where
  a : Triple (fun i => (v i).p0)
  b : Triple (fun i => (v i).p1)
  c : Triple (fun i => (v i).p2)
  normal : Triple (fun i => (v i).normal)

theorem Triple.fixed (v : E3) : Triple (fun _ => v) :=
  ⟨.fixed _,.fixed _,.fixed _⟩

theorem Face.fixed (v : EFacet) : Face (fun _ => v) :=
  ⟨.fixed _,.fixed _,.fixed _,.fixed _⟩

theorem Triple.value {v : Input → E3} (h : Triple v) {t : Input → Rat} (s : Num word t) :
    Nonempty (Vec word (fun i => (v i).value (t i))) := by
  obtain ⟨x⟩ := h.x.value s
  obtain ⟨y⟩ := h.y.value s
  obtain ⟨z⟩ := h.z.value s
  exact ⟨Calc.vec x y z⟩

theorem Face.slots {f : Input → EFacet} (h : Face f) (k : Nat) :
    Form (fun i => facetSlots (f i) k) := by
  match k with
  | 0 => exact h.a.x
  | 1 => exact h.a.y
  | 2 => exact h.a.z
  | 3 => exact h.b.x
  | 4 => exact h.b.y
  | 5 => exact h.b.z
  | 6 => exact h.c.x
  | 7 => exact h.c.y
  | 8 => exact h.c.z
  | 9 => exact h.normal.x
  | 10 => exact h.normal.y
  | 11 => exact h.normal.z
  | k+12 => exact h.a.x

end Bridge.Emit.Fixed
