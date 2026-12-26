import Bridge.EmitChecks
import Bridge.FixedTail

namespace Bridge.Emit.Fixed
open Complexity ConvexUnfolding GateInit
open SectionC DividedDifference ExprSafety LiteralStellarBirth
open AnalyticCircuit AnnotatedFiniteFamily
open SectionI Reg2
open SectionI.Reg (ratWord ratWord_represents)
open SectionC.CircuitBounds

open LiteralStellarHistory LiteralBodyCertificate
noncomputable section

private def extra (fs : List EFacet) : Option Nat := do
  let n ← checkDomains (normals fs)
  let s ← checkSigns (LiteralBodyCertificate.signs fs)
  return max n s

theorem Faces.cert {fs : Input → List EFacet} (h : Faces fs) :
    Counter (fun i => checkBody (fs i)) Certificate.domain ∧
    Counter (fun i => checkBody (fs i)) Certificate.error := by
  have aux : Counter (fun i => extra (fs i)) id := by
    apply h.norms.domain.merge h.signs.signs
    intro i c hc
    rw [extra] at hc
    obtain ⟨n,hn,w⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨s,hs,r⟩ := Option.bind_eq_some_iff.mp w
    exact ⟨n,s,hn,hs,(Option.some.inj r).symm⟩
  constructor
  · apply h.coords.coordinates.1.merge aux
    intro i c hc
    rw [checkBody] at hc
    obtain ⟨x,hx,w⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨n,hn,w⟩ := Option.bind_eq_some_iff.mp w
    obtain ⟨s,hs,r⟩ := Option.bind_eq_some_iff.mp w
    refine ⟨x,max n s,hx,?_,by rw [← Option.some.inj r]; rfl⟩
    simp only [extra,hn,hs,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · apply h.coords.coordinates.2.pull
    intro i c hc
    rw [checkBody] at hc
    obtain ⟨x,hx,w⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨_,_,w⟩ := Option.bind_eq_some_iff.mp w
    obtain ⟨_,_,r⟩ := Option.bind_eq_some_iff.mp w
    exact ⟨x,hx,by rw [← Option.some.inj r]⟩

structure Unary (f : Input → Nat) where
  run : Word → Word
  poly : PolyTime run
  spec : ∀ i, lengthOf run i = f i

variable {H : Word → Word}

private theorem cert_counter (m : Certificate → Nat)
    (cnt : Counter (fun i => checkBody
      (FixedPhysical.facets (N i) (J i) (T i) (lengthOf H i))) m) :
    Nonempty (Unary (fun i => m (Concrete.certificate i.2 (lengthOf H i)))) := by
  obtain ⟨run,poly,spec⟩ := cnt
  refine ⟨run,poly,fun i => spec i _ ?_⟩
  exact (FixedPhysical.specification (N i) (J i) (T i) (lengthOf H i)).2.2.2.1

def domain (hp : PolyTime H) :
    Unary (fun i => (Concrete.certificate i.2 (lengthOf H i)).domain) :=
  Classical.choice (cert_counter _ (fixedFaces hp).cert.1)

def error (hp : PolyTime H) :
    Unary (fun i => (Concrete.certificate i.2 (lengthOf H i)).error) :=
  Classical.choice (cert_counter _ (fixedFaces hp).cert.2)

end
end Bridge.Emit.Fixed
