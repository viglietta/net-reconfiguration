import FlatEquivalent
import HullTree
import WireTime
import WireBack

namespace NetSpace.Triangle.Input
open Complexity Bridge
open Bloom.Search.Binary.Gen
open ConvexUnfolding
set_option maxHeartbeats 900000

def expand (x : Input) : Instance where
  n := x.n
  e := x.mesh.edges.length
  mesh := x.form
  valid := by
    obtain ⟨_,_,u⟩ := x.layout_exists
    obtain ⟨d,s,_⟩ := x.realize u
    exact ⟨d,s⟩
  start := x.a
  goal := x.b

theorem graph_eq (x : Input) : x.expand.system = x.system := by
  have inc : (fun v i => incident x.form v i = true) =
      (fun v (i : Fin x.mesh.edges.length) => Pivot.actual x.data v i) := by
    funext v i
    apply propext
    rw [incident,decide_eq_true_eq]
    exact (x.label_incidence v i).symm
  have nets : (fun r => NetSpace.Net x.form (mode r)) = x.net := by
    funext r a
    exact propext (x.net_equivalence r a).symm
  unfold Instance.system expand system
  dsimp only
  rw [inc,nets]

theorem transitions (x : Input) (r : Rule) (k : Moves) (u v : x.Cut) :
    x.expand.system.step r k u v ↔ x.system.step r k u v := by
  have h : ∀ s t : System, s = t → ∀ b c : t.Cuts,
      ∃ b' c' : s.Cuts, HEq b' b ∧ HEq c' c ∧ (s.step r k b' c' ↔ t.step r k b c) := by
    rintro _ _ rfl b c
    exact ⟨b,c,HEq.rfl,HEq.rfl,Iff.rfl⟩
  obtain ⟨b,c,e,f,t⟩ := h _ _ x.graph_eq u v
  have m : b = u := eq_of_heq e
  have n : c = v := eq_of_heq f
  subst b; subst c
  exact t

theorem same_answer (x : Input) (r : Rule) (k : Moves) :
    x.expand.system.connects r k ↔ x.problem r k.cap := by
  rw [graph_eq,x.rules]

theorem expand_poly :
    ∃ f : Word → Word, PolyTime f ∧ ∀ x : Input, f x.word = x.expand.word := by
  have mesh : Fast Input.word (fun x => x.form.word) := form_poly
  have ends : Fast Input.word (fun x => pairWords (hinges x.a) (hinges x.b)) := by
    apply (Mesh.back (Fast.self Input.word)).change
    intro x
    rfl
  exact mesh.pair ends

theorem polynomial_isomorphism :
    ∃ f g : Word → Word, PolyTime f ∧ PolyTime g ∧
      ∀ x : Input, f x.word = x.expand.word ∧ g x.expand.word = x.word ∧
        x.expand.system = x.system := by
  obtain ⟨f,p,h⟩ := expand_poly
  obtain ⟨g,q,u⟩ := inverse_poly
  exact ⟨f,g,p,q,fun x => ⟨h x,u x,x.graph_eq⟩⟩


end NetSpace.Triangle.Input
