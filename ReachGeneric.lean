import ReachDrive

namespace Bloom.Search.Binary.Turn
open Bridge Complexity SingleCut ConvexUnfolding SectionE.RegisteredPairMaps
open GateInit Gen
open RealSpace.Radical.Bits.Machine (Service)
open SectionI.Reg (rep)

namespace ReachStep
def maskHeader (w : Word) (n : Nat) := pairWords (Controller.field (n+2) n) w

theorem maskHeader_ok (w : Word) (n : Nat) : (parse (maskHeader w n)).1 = n := by
  have lt : n+2 < 2^(n+2) := Nat.lt_two_pow_self
  change min (Controller.value (firstWord (maskHeader w n))) (maskHeader w n).length = n
  rw [maskHeader,firstWord_pair,Controller.value_field _ _ (by omega),
    pairWords_length,Controller.length_field,min_eq_left (by omega)]

variable {X : Type} {w : X → Word} {n : X → Nat} {a z : ∀ x, Masks.Mask (n x)}

theorem trigger (s : Len w n) :
    Fast w (fun x => Controller.field (n x + 2) (n x)) := by
  obtain ⟨r,t,u⟩ := s.add (Len.const 2)
  obtain ⟨l,p,h⟩ := s
  exact ⟨_,len_poly t p,fun x => by simp [u,h,rep]⟩

theorem begin_fast (ha : Fast w (fun x => Bridge.hinges (a x)))
    (hz : Fast w (fun x => Bridge.hinges (z x))) :
    Fast w (fun x => beginCode (a x) (z x)) := by
  have size : Len w n := ha.len.change (fun x => by simp only [hingeCount])
  have zero : Fast w (fun x => Controller.field (n x+2) 0) := by
    obtain ⟨r,t,u⟩ := size.add (Len.const 2)
    exact ⟨_,repeat_poly false t,fun x => by simp [u,rep,field_zero]⟩
  have flip {f : ∀ x, Masks.Mask (n x)} (h : Fast w (fun x => Bridge.hinges (f x))) :
      Fast w (fun x => Controller.field (n x+2) (Masks.pack (n x) (f x))) := by
    obtain ⟨r,t,u⟩ := h
    exact ⟨_,cat_poly (map_poly Bool.not t) (const_poly [false,false]),
      fun x => by simp only [u,mask_field]⟩
  apply (zero.cat ((trigger size).cat (zero.cat ((flip ha).cat (flip hz))))).change
  intro x
  simp only [beginCode,Controller.encode,Space.code,Space.frameCode,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]

theorem can_path {L : Complexity.Language} (P : Alternatives.Routine L)
    (ha : Fast w (fun x => Bridge.hinges (a x))) (hz : Fast w (fun x => Bridge.hinges (z x))) :
    Can w (fun x => verdict P (maskHeader (w x) (n x)) (a x) (z x) = true) := by
  have size : Len w n := ha.len.change (fun x => by simp only [hingeCount])
  have h : Fast w (fun x => maskHeader (w x) (n x)) := (trigger size).pair (Fast.self _)
  have u := (Fast.const [false,false]).cat (h.pair (begin_fast ha hz))
  obtain ⟨f,t,e⟩ := u
  obtain ⟨g,r,b⟩ := h
  obtain ⟨c,k,l⟩ := polyTime_output_length r
  obtain ⟨d,j,v⟩ := cap_poly P
  have poly := (PolynomialBound.power d j).comp (PolynomialBound.power c k)
  let answer (x : X) := verdict P (maskHeader (w x) (n x)) (a x) (z x)
  have q : Service w answer := by
    refine ⟨f,step P,t,step_time P,_,poly,?_⟩
    intro x
    have e1 : (maskHeader (w x) (n x)).length ≤ powerBound c k (w x).length := by
      simpa only [b] using l (w x)
    rw [e]
    exact Plan.larger (trace P _ (a x) (z x) (maskHeader_ok _ _))
      ((v _).trans (powerBound_mono _ _ e1))
  exact Can.service q

end ReachStep

namespace Can
open ReachStep
variable {X : Type} {w : X → Word} {n : X → Nat}
    {a z : ∀ x, Masks.Mask (n x)} {R : ∀ x, Masks.Mask (n x) → Masks.Mask (n x) → Prop}

abbrev Pair (n : X → Nat) := Σ x, Masks.Mask (n x) × Masks.Mask (n x)

theorem reachable (ha : Fast w (fun x => Bridge.hinges (a x))) (hz : Fast w (fun x => Bridge.hinges (z x)))
    (h : Can (fun y : Pair n => pairWords (w y.1) (pairWords (Bridge.hinges y.2.1) (Bridge.hinges y.2.2)))
      (fun y => R y.1 y.2.1 y.2.2)) :
    Can w (fun x => Reach (R x) (a x) (z x)) := by
  let name := fun y : Pair n => code (maskHeader (w y.1) (n y.1)) y.2.1 y.2.2
  have u := Fast.self name
  have p := ((u.call firstWord_polyTime).call secondWord_polyTime).pair (u.call secondWord_polyTime)
  have lift : Fast name (fun y : Pair n => pairWords (w y.1)
      (pairWords (Bridge.hinges y.2.1) (Bridge.hinges y.2.2))) := by
    apply p.change
    intro y
    simp only [name,code,maskHeader,firstWord_pair,secondWord_pair]
  obtain ⟨L,s,e⟩ := h.via id lift
  obtain ⟨P⟩ := Alternatives.exists_routine s
  apply (can_path P ha hz).change
  intro x
  rw [verdict,Space.path_iff _ _ _ Masks.surjective]
  have eq : (fun v u : Masks.Mask (n x) =>
      P.answer (code (maskHeader (w x) (n x)) v u) = true) = R x := by
    funext v u
    exact propext ((P.spec _).trans (e ⟨x,v,u⟩))
  rw [eq]

end Can
end Bloom.Search.Binary.Turn
