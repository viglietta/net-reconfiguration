import Blooming.BitMachineEvery
import Blooming.SearchHinge

namespace NetSpace
open Bloom.Search.Binary.Gen Bloom.Search.Binary.Turn
open ConvexUnfolding.SectionI.Reg (rep)
open SingleCut Complexity
set_option maxHeartbeats 800000

def picks {m : Nat} (p : Fin m → Bool) := ((List.finRange m).filter p).length

theorem one_pick {m : Nat} {p : Fin m → Bool} :
    picks p = 1 ↔ ∃ i, ∀ j, p j = true ↔ j = i := by
  unfold picks
  have nd := (List.nodup_finRange m).filter p
  rw [List.length_eq_one_iff]
  apply exists_congr
  intro i
  have mem (j : Fin m) : j ∈ (List.finRange m).filter p ↔ p j = true := by simp
  constructor
  · intro h j
    rw [← mem,h,List.mem_singleton]
  · intro h
    obtain ⟨k,eq⟩ := List.length_eq_one_iff.mp
      (show ((List.finRange m).filter p).length = 1 from
        ((List.perm_ext_iff_of_nodup nd (show [i].Nodup by simp)).mpr
          (fun j => by rw [mem,h,List.mem_singleton])).length_eq)
    have e := (h k).mp ((mem _).mp (by simp [eq]))
    rwa [e] at eq

section
variable {X : Type} {w : X → Word} {m : X → Nat}
    {f g : X → Bool} {j k : X → Nat}

theorem eqNat (a : Len w j) (b : Len w k) : Bit w (fun x => decide (j x = k x)) := by
  exact (Fast.eq a b).change fun x => by simp [rep]

theorem joinB (op : Bool → Bool → Bool) (a : Bit w f) (b : Bit w g) :
    Bit w (fun x => op (f x) (g x)) := by
  obtain ⟨u,hu,s⟩ := a
  obtain ⟨v,hv,t⟩ := b
  exact ⟨_,Bridge.GateInit.bool_poly op hu hv,fun x => by simp [s,t]⟩

theorem picks_fast (len : Len w m) {p : ∀ x, Fin (m x) → Bool}
    (hit : Bit (more w m) (fun x => p x.1 x.2)) :
    Len w (fun x => picks (p x)) := by
  apply Fast.change (loop len (Bit.branch hit (Fast.const [true]) (Fast.const [])))
  intro x
  change ((List.finRange (m x)).flatMap (fun i => if p x i then [true] else [])) = rep (picks (p x))
  unfold picks
  induction List.finRange (m x) with
  | nil => rfl
  | cons a l ih =>
    cases e : p x a <;> simp [e,ih,rep,List.replicate_succ]

theorem any_fast (len : Len w m) {p : ∀ x, Fin (m x) → Bool}
    (hit : Bit (more w m) (fun x => p x.1 x.2)) :
    Can w (fun x => ∃ i, p x i = true) := by
  have b := (Can.bit (eqNat (picks_fast (p:=p) len hit) (Len.const 0))).not
  apply b.change
  intro x
  simp [picks,List.eq_nil_iff_forall_not_mem]

def changed {e : Nat} (a b : Masks.Mask e) := picks (fun i => a i && !(b i)) = 1

theorem changed_iff {e : Nat} {a b : Masks.Mask e} :
    changed a b ∧ changed b a ↔
      ∃ i j, a i = true ∧ b i = false ∧ a j = false ∧ b j = true ∧
        ∀ k, k ≠ i → k ≠ j → a k = b k := by
  simp only [changed,one_pick,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨i,p⟩,⟨j,q⟩⟩
    obtain ⟨s,t⟩ := (p i).mpr rfl
    obtain ⟨u,v⟩ := (q j).mpr rfl
    refine ⟨i,j,s,t,v,u,fun k ki kj => ?_⟩
    have n := mt (p k).mp ki
    have l := mt (q k).mp kj
    cases h : a k <;> cases g : b k <;> simp_all
  · rintro ⟨i,j,ai,bi,aj,bj,k⟩
    constructor
    · refine ⟨i,fun e => ⟨fun u => ?_,fun eq => eq.symm ▸ And.intro ai bi⟩⟩
      by_contra h
      by_cases g : e = j
      · subst e; simp [aj] at u
      rw [k e h g] at u
      simp [u.1] at u
    · refine ⟨j,fun e => ⟨fun u => ?_,fun eq => eq.symm ▸ And.intro bj aj⟩⟩
      by_contra h
      by_cases g : e = i
      · subst e; simp [bi] at u
      rw [k e g h] at u
      simp [u.1] at u

theorem change_fast {a b : ∀ x, Masks.Mask (m x)} (len : Len w m)
    (p : Mask w a) (q : Mask w b) : Can w (fun x => changed (a x) (b x)) := by
  have left := Mask.test (p.lift m) (idx w m)
  have right := Mask.test (q.lift m) (idx w m)
  have t := picks_fast len (p:=fun x i => a x i && !(b x i))
    (joinB (fun i j => i && !j) left right)
  exact (Can.bit (eqNat t (Len.const 1))).change fun _ => by simp [changed]
end
end NetSpace
