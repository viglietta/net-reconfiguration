import SyntaxCheck
import NetCompleteness
import Validation

namespace NetSpace
open Complexity Bridge
open Bloom.Search.Binary.Gen Bloom.Search.Binary.Turn
open Geometry (Valid)
set_option maxHeartbeats 620000

def netLanguage (r : Rule) (k : Moves) (w : Word) :=
  ∃ x : Instance, w = x.word ∧ x.system.connects r k

theorem Instance.word_injective : Function.Injective Instance.word := by
  intro x y h
  have e : x.record = y.record := Record.word_injective h
  cases x
  cases y
  cases e
  rfl

theorem netLanguage_iff (r : Rule) (k : Moves) (x : Instance) :
    netLanguage r k x.word ↔ x.system.connects r k := by
  constructor
  · rintro ⟨y,e,h⟩
    exact Instance.word_injective e ▸ h
  · exact fun h => ⟨x,rfl,h⟩

theorem accepted_instance {r : Rule} {k : Moves} {w : Word} (h : netLanguage r k w) :
    ∃ x : Instance, x.word = w ∧ (∃ d, Surface x.mesh d) ∧
      x.system.isNet r x.start ∧ x.system.isNet r x.goal := by
  obtain ⟨x,e,s,t,_⟩ := h
  exact ⟨x,e.symm,x.valid,s,t⟩

theorem invalid_rejected (r : Rule) (k : Moves) {w : Word}
    (h : ¬∃ x : Instance, x.word = w) : ¬netLanguage r k w :=
  fun yes => h (let ⟨x,e,_⟩ := accepted_instance yes; ⟨x,e⟩)

theorem malformed_rejected (r : Rule) (k : Moves) {w : Word}
    (h : ¬∃ x : Record, x.word = w) : ¬netLanguage r k w := by
  apply invalid_rejected r k
  rintro ⟨x,e⟩
  exact h ⟨x.record,e⟩

theorem invalid_surface_rejected (r : Rule) (k : Moves) (x : Record)
    (h : ¬∃ d, Surface x.mesh d) : ¬netLanguage r k x.word := by
  rintro ⟨y,e,_⟩
  have p : x = y.record := Record.word_injective e
  subst x
  exact h y.valid

theorem invalid_endpoints_rejected (r : Rule) (k : Moves) (x : Instance)
    (h : ¬(x.system.isNet r x.start ∧ x.system.isNet r x.goal)) :
    ¬netLanguage r k x.word := by
  intro yes
  have u := (netLanguage_iff r k x).mp yes
  exact h ⟨u.1,u.2.1⟩

theorem Record.start_layout :
    Can Record.word (fun x => ∃ p, Mesh.Layout x.mesh x.start p) := by
  obtain ⟨P,h,t⟩ := Can.const (w:=(id : Word → Word)) True
  have m : Fast Record.word (fun x => x.mesh.word) := Mesh.front (Fast.self Record.word)
  have a : Fast Record.word (fun x => hinges x.start) := Mesh.front (Mesh.back (Fast.self Record.word))
  apply (Mesh.can_layout Record.mesh Record.start m a P h).change
  intro x
  exact exists_congr fun p => and_iff_left ((t _).mpr trivial)

theorem Record.check {Q : Record → Prop} (c : Can Record.word Q) :
    Can id (fun w => ∃ x : Record, w = x.word ∧ Q x) := by
  apply (syntax_check.and (c.via Record.parse Record.reencode)).change
  intro w
  constructor
  · rintro ⟨⟨x,rfl⟩,p⟩
    exact ⟨x,rfl,by simpa using p⟩
  · rintro ⟨x,rfl,p⟩
    exact ⟨⟨x,rfl⟩,by simpa using p⟩

theorem total_membership (r : Rule) (k : Moves) :
    TapeSpace.InPSPACE (netLanguage r k) := by
  obtain ⟨L,s,ok⟩ := uniform_membership r k
  have pass : Can Record.word (fun x => L x.word) := ⟨L,s,fun _ => Iff.rfl⟩
  have testAll := Record.check (Validation.check_record.and (Record.start_layout.and pass))
  have dec : Can id (netLanguage r k) := by
    apply testAll.change
    intro w
    constructor
    · rintro ⟨x,rfl,v,⟨p,h⟩,t⟩
      let y : Instance := ⟨x.n,x.e,x.mesh,(Geometry.valid_iff h).mp v,x.start,x.goal⟩
      exact ⟨y,rfl,(ok y).mp t⟩
    · rintro ⟨y,rfl,q⟩
      obtain ⟨p,h,_⟩ := q.1
      exact ⟨y.record,rfl,(Geometry.valid_iff h).mpr y.valid,⟨p,h⟩,(ok y).mpr q⟩
  obtain ⟨P,hp,e⟩ := dec
  have eq : P = netLanguage r k := funext fun w => propext (e w)
  rwa [← eq]

end NetSpace
