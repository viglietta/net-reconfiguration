import HardHull
import TriEncode

namespace NetSpace.Triangle
open Bridge SingleCut Complexity ConvexUnfolding
open Bloom.Search.Binary.Turn Bloom.Search.Binary.Gen

set_option maxRecDepth 18000
set_option maxHeartbeats 1300000

namespace Input

def word (x : Input) : Word := Tri.word x.data x.a x.b

theorem erase (x : Input) : Tri.erase x.fullWord = x.word :=
  Tri.erase_ok x.parsed x.good rfl x.a x.b

theorem restore (x : Input) : Tri.restore x.word = x.fullWord :=
  Tri.restore_ok x.parsed x.good rfl x.a x.b

end Input

def language (r : Rule) (how : Option Bool) : Language := fun w =>
  ∃ x : Input, w = x.word ∧ x.problem r how

theorem target_wellformed {r : Rule} {how : Option Bool} {w : Word}
    (h : target r how w) : ∃ x : Input, w = x.fullWord := by
  cases how with
  | none =>
    obtain ⟨bits,M,a,b,p,e,_⟩ := (Binary.exact r w).mp h
    rw [BinaryTarget.parseMesh] at p
    obtain ⟨d,hd,good⟩ := Option.bind_eq_some_iff.mp p
    exact ⟨⟨bits,d,M,hd,good,a,b⟩,e⟩
  | some cap =>
    obtain ⟨bits,d,M,a,b,hd,good,e,_⟩ := (Pivot.exact cap r w).mp h
    exact ⟨⟨bits,d,M,hd,good,a,b⟩,e⟩

theorem check (r : Rule) (how : Option Bool) (w : Word) :
    language r how w ↔ target r how (Tri.restore w) ∧ Tri.erase (Tri.restore w) = w := by
  constructor
  · rintro ⟨x,rfl,h⟩
    rw [x.restore]
    exact ⟨(target_iff x r how).mpr h,x.erase⟩
  · rintro ⟨ok,eq⟩
    obtain ⟨x,h⟩ := target_wellformed ok
    rw [h] at ok eq
    exact ⟨x,eq.symm.trans x.erase,(target_iff x r how).mp ok⟩

theorem word_iff (r : Rule) (how : Option Bool) (x : Input) :
    language r how x.word ↔ x.problem r how := by
  rw [check,x.restore,x.erase,and_iff_left rfl,target_iff]

theorem language_member (r : Rule) (how : Option Bool) : TapeSpace.InPSPACE (language r how) := by
  have dec : Can id (fun w => target r how (Tri.restore w)) :=
    Can.map (target_member r how) (g:=Tri.restore)
      ⟨_,Tri.restore_poly,fun _ => rfl⟩ (fun _ => Iff.rfl)
  have eq : Bit id (fun w => decide (Tri.erase (Tri.restore w) = w)) :=
    ⟨_,GateInit.eq_poly (Tri.erase_poly.comp Tri.restore_poly) polyTime_id,fun _ => rfl⟩
  have both : Can id (language r how) :=
    (dec.and (Can.bit eq)).change fun w => by rw [decide_eq_true_eq,← check]
  obtain ⟨L,space,ok⟩ := both
  exact (show L = language r how from funext fun w => propext (ok w)) ▸ space

theorem membership (r : Rule) (how : Option Bool) :
    Can Input.word (fun x => x.problem r how) :=
  ⟨_,language_member r how,word_iff r how⟩

theorem hardness (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ w, ∃ x : Input,
      f w = x.word ∧ x.close ∧ ∀ r how, A w ↔ x.problem r how := by
  obtain ⟨f,t,ok⟩ := fullHardness A h
  refine ⟨_,Tri.erase_poly.comp t,?_⟩
  intro w
  obtain ⟨x,eq,close,answers⟩ := ok w
  exact ⟨x,(congrArg Tri.erase eq).trans x.erase,close,answers⟩

theorem complete (r : Rule) (how : Option Bool) : Bridge.Complete (language r how) := by
  refine ⟨language_member r how,?_⟩
  intro A h
  obtain ⟨f,t,ok⟩ := hardness A h
  refine ⟨f,t,?_⟩
  intro w
  obtain ⟨x,eq,_,answers⟩ := ok w
  rw [eq,word_iff]
  exact answers r how

abbrev Given (r : Rule) := {x : Input // x.net r x.a ∧ x.net r x.b}

theorem given_membership (r : Rule) (how : Option Bool) :
    Can (fun x : Given r => x.val.word)
      (fun x => Reach (x.val.step r how) x.val.a x.val.b) := by
  refine ((membership r how).via Subtype.val (Fast.self _)).change ?_
  intro x
  exact ⟨fun h => h.2.2,fun h => ⟨x.property.1,x.property.2,h⟩⟩

theorem given_hardness (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ w r, ∃ x : Given r,
      f w = x.val.word ∧ x.val.close ∧
      ∀ how, A w ↔ Reach (x.val.step r how) x.val.a x.val.b := by
  obtain ⟨f,t,ok⟩ := hardness A h
  refine ⟨f,t,?_⟩
  intro w r
  obtain ⟨x,e,c,a⟩ := ok w
  have start := x.strict_to_rule r x.a c.2.2.2.1
  have stop := x.strict_to_rule r x.b c.2.2.2.2
  exact ⟨⟨x,start,stop⟩,e,c,fun how => (a r how).trans
    ⟨fun h => h.2.2,fun h => ⟨start,stop,h⟩⟩⟩

end NetSpace.Triangle
