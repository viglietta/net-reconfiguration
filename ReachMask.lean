import ReachGeneric

namespace Bloom.Search.Binary.Turn.Can
open Bridge Complexity SingleCut ConvexUnfolding SectionE.RegisteredPairMaps
open GateInit Gen
open SectionI.Reg (rep)

variable {X : Type} {w : X → Word} {n : X → Nat} {P : ∀ x, Masks.Mask (n x) → Prop}

def maskTail {k : Nat} (a : Masks.Mask (k+1)) : Masks.Mask k := fun i => a i.succ

def checkWitness {k : Nat} (q : Masks.Mask k → Prop) (a b : Masks.Mask (k+1)) : Prop :=
  b 0 = false ∨ q (maskTail a)

theorem checkWitness_iff {k : Nat} (q : Masks.Mask k → Prop) :
    Reach (checkWitness q) (fun _ => false) (fun _ => true) ↔ ∃ a, q a := by
  constructor
  · intro path
    have keep : ∀ a b, Reach (checkWitness q) a b → a 0 = false → b 0 = false ∨ ∃ i, q i := by
      intro a b p
      induction p with
      | refl => exact fun h => Or.inl h
      | @step a b c edge _ ih =>
        intro _
        rcases edge with h|h
        · exact ih h
        exact Or.inr ⟨_,h⟩
    exact (keep _ _ path rfl).resolve_left (by decide)
  · rintro ⟨a,h⟩
    let u : Masks.Mask (k+1) := Fin.cases false a
    have e : maskTail u = a := funext fun i => Fin.cases_succ ..
    exact .step (b:=u) (.inl rfl) (.single (.inr (e.symm ▸ h)))

theorem const_mask (hn : Len w n) (b : Bool) :
    Fast w (fun x => Bridge.hinges (m:=n x) (fun _ => b)) := by
  obtain ⟨r,t,u⟩ := hn
  exact ⟨_,repeat_poly (!b) t,fun x => by simp [u,rep,Bridge.hinges]⟩

theorem exists_mask (hn : Len w n)
    (h : Can (fun y : Σ x, Masks.Mask (n x) => pairWords (w y.1) (Bridge.hinges y.2))
      (fun y => P y.1 y.2)) :
    Can w (fun x => ∃ a, P x a) := by
  let k (x : X) := n x + 1
  let name (y : Pair k) := pairWords (w y.1)
    (pairWords (Bridge.hinges y.2.1) (Bridge.hinges y.2.2))
  have hk : Len w k := hn.add (Len.const 1)
  apply (reachable (R:=fun x => checkWitness (P x)) (const_mask hk false)
    (const_mask hk true) ?_).change (fun x => checkWitness_iff _)
  have s := Fast.self name
  have p := s.call firstWord_polyTime
  have u := s.call secondWord_polyTime
  have a := (u.call firstWord_polyTime).tail
  have b := (u.call secondWord_polyTime).sign
  have left : Can name (fun y => y.2.2 0 = false) := by
    apply (Can.bit b).change
    intro y
    simp only [name,secondWord_pair,Bridge.hinges,k,List.ofFn_succ,
      List.headD_cons,Bool.not_eq_true']
  have right : Can name (fun y => P y.1 (maskTail y.2.1)) := by
    apply h.via (fun y : Pair k => ⟨y.1,maskTail y.2.1⟩)
    apply (p.pair a).change
    intro y
    simp only [name,firstWord_pair,secondWord_pair,Bridge.hinges,k,List.ofFn_succ,
      List.tail_cons,maskTail]
  exact left.or right

theorem forall_mask (hn : Len w n)
    (h : Can (fun y : Σ x, Masks.Mask (n x) => pairWords (w y.1) (Bridge.hinges y.2))
      (fun y => P y.1 y.2)) :
    Can w (fun x => ∀ a, P x a) :=
  (exists_mask (P:=fun x a => ¬P x a) hn h.not).not.change (fun _ => by simp)

end Bloom.Search.Binary.Turn.Can
