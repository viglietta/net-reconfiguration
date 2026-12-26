import Bridge.EmitCounter
import Bridge.EmitTrace

namespace Bridge.Emit.Fixed
open Complexity ConvexUnfolding GateInit
open SectionC DividedDifference ExprSafety LiteralStellarBirth
open AnalyticCircuit AnnotatedFiniteFamily
open SectionI Reg2
open SectionI.Reg (ratWord ratWord_represents)
open SectionC.CircuitBounds

open LiteralStellarHistory LiteralBodyCertificate

inductive Rows {A : Type} (get : A → Expr) : (Input → List A) → Prop where
  | nil : Rows get (fun _ => [])
  | cons {x : Input → A} {xs} :
      Form (fun i => get (x i)) → Rows get xs → Rows get (fun i => x i :: xs i)

namespace Rows
theorem append {A : Type} {g : A → Expr} {xs ys : Input → List A} (h : Rows g xs)
    (k : Rows g ys) : Rows g (fun i => xs i ++ ys i) := by
  induction h with
  | nil => exact k
  | cons f _ ih => exact .cons f ih

theorem domain {xs : Input → List Expr} (h : Rows id xs) :
    Counter (fun i => checkDomains (xs i)) id := by
  induction h with
  | nil => exact .zero (by intro i a e; exact (Option.some.inj e).symm)
  | cons e _ ih =>
    apply e.domain.merge ih
    intro i z eq
    rw [checkDomains] at eq
    obtain ⟨a,ha,w⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨m,hm,r⟩ := Option.bind_eq_some_iff.mp w
    exact ⟨a,m,ha,hm,(Option.some.inj r).symm⟩

private theorem checkCoordinate_read (x : Coordinate) (a : Annotation)
    (h : checkCoordinate x = some a) : annotate x.circuit = some a := by
  rw [checkCoordinate] at h
  obtain ⟨b,e,w⟩ := Option.bind_eq_some_iff.mp h
  split at w
  · exact e.trans w
  · contradiction

theorem coordinates {xs : Input → List Coordinate} (h : Rows Coordinate.circuit xs) :
    Counter (fun i => checkCoordinates (xs i)) CoordinateCertificate.domain ∧
    Counter (fun i => checkCoordinates (xs i)) CoordinateCertificate.error := by
  induction h with
  | nil =>
    constructor <;> exact .zero (by intro i a e; rw [checkCoordinates,Option.some.injEq] at e; rw [←e])
  | cons e _ ih =>
    constructor
    · apply e.domain.merge ih.1
      intro i z eq
      rw [checkCoordinates] at eq
      obtain ⟨a,ha,w⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨m,hm,r⟩ := Option.bind_eq_some_iff.mp w
      exact ⟨a,m,checkCoordinate_read _ _ ha,hm,by rw [← Option.some.inj r]⟩
    · apply e.error.merge ih.2
      intro i z eq
      rw [checkCoordinates] at eq
      obtain ⟨a,ha,w⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨m,hm,r⟩ := Option.bind_eq_some_iff.mp w
      exact ⟨a,m,checkCoordinate_read _ _ ha,hm,by rw [← Option.some.inj r]⟩

private theorem checkSign_read (x : SignCondition) (a : Annotation)
    (h : checkSign x = some a) : annotate x.circuit = some a := by
  rw [checkSign] at h
  obtain ⟨b,e,w⟩ := Option.bind_eq_some_iff.mp h
  split at w <;> split at w <;> first | exact e.trans w | contradiction

theorem signs {xs : Input → List SignCondition} (h : Rows SignCondition.circuit xs) :
    Counter (fun i => checkSigns (xs i)) id := by
  induction h with
  | nil => exact .zero (by intro i a e; exact (Option.some.inj e).symm)
  | cons e _ ih =>
    apply e.sign.merge ih
    intro i z eq
    rw [checkSigns] at eq
    obtain ⟨a,ha,w⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨m,hm,r⟩ := Option.bind_eq_some_iff.mp w
    exact ⟨a,m,checkSign_read _ _ ha,hm,(Option.some.inj r).symm⟩

end Rows

theorem Face.area {f : Input → EFacet} (h : Face f) : Form (fun i => physicalArea (f i)) := by
  have ex := Form.plus h.b.x (.neg h.a.x)
  have ey := Form.plus h.b.y (.neg h.a.y)
  have gx := Form.plus h.c.x (.neg h.a.x)
  have gy := Form.plus h.c.y (.neg h.a.y)
  exact .times (.plus (.times ex gy) (.neg (.times ey gx))) (.recip (.times (.fixed 2) h.normal.z))

theorem Triple.coordinates {p : Input → E3} (h : Triple p) :
    Rows Coordinate.circuit (fun i => pointCoordinates (p i)) :=
  .cons h.x (.cons h.y (.cons h.z .nil))

theorem Faces.coords {fs : Input → List EFacet} (h : Faces fs) :
    Rows Coordinate.circuit (fun i => coordinates (fs i)) := by
  induction h with
  | nil => exact .nil
  | cons f _ ih =>
    exact ((f.a.coordinates.append f.b.coordinates).append f.c.coordinates).append ih

theorem Faces.norms {fs : Input → List EFacet} (h : Faces fs) :
    Rows id (fun i => normals (fs i)) := by
  induction h with
  | nil => exact .nil
  | cons f _ ih =>
    exact .cons f.normal.x (.cons f.normal.y (.cons f.normal.z ih))

theorem Faces.signs {fs : Input → List EFacet} (h : Faces fs) :
    Rows SignCondition.circuit (fun i => LiteralBodyCertificate.signs (fs i)) := by
  induction h with
  | nil => exact .nil
  | cons f _ ih => exact .cons f.area (.cons f.normal.z ih)

end Bridge.Emit.Fixed
