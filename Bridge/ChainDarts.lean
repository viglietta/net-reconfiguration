import Bridge.ChainIndexed

namespace Bridge.Chain.Patch
open Column ColumnFaces

def dart (f : Triangle) (v w : Nat) :=
  (v = f.1 ∧ w = f.2.1) ∨ (v = f.2.1 ∧ w = f.2.2) ∨ (v = f.2.2 ∧ w = f.1)

structure Coherent (n : Nat) (T : Triangle → Prop) : Prop where
  below : ∀ f, T f → ∀ v, corner f v → v < n
  uniq : ∀ f g, T f → T g → ∀ v w, dart f v w → dart g v w → f = g

private theorem split {n : Nat} {T : Triangle → Prop}
    (good : Coherent n T) {a b c : Nat} (old : T (a,b,c))
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    Coherent (n+1) (Column.insert T n (a,b,c)) := by
  have ha := good.below _ old a (.inl rfl)
  have hb := good.below _ old b (.inr (.inl rfl))
  have hc := good.below _ old c (.inr (.inr rfl))
  let child (f : Triangle) := f = (a,b,n) ∨ f = (b,c,n) ∨ f = (c,a,n)
  have mixed (f g : Triangle) (hf : T f ∧ f ≠ (a,b,c)) (hg : child g)
      (v w : Nat) (p : dart f v w) (q : dart g v w) : False := by
    have hv := good.below f hf.1 v (by unfold corner; unfold dart at p; grind only)
    have hw := good.below f hf.1 w (by unfold corner; unfold dart at p; grind only)
    apply hf.2
    apply good.uniq _ _ hf.1 old v w p
    rcases hg with rfl|rfl|rfl <;> simp only [dart] at q ⊢ <;> grind only
  constructor
  · intro f hf v h
    rcases hf with ⟨mem,_⟩|rfl|rfl|rfl
    · exact Nat.lt_succ_of_lt (good.below _ mem _ h)
    all_goals simp only [corner] at h; grind only
  · intro f g hf hg v w p q
    rcases hf with h|h <;> rcases hg with k|k
    · exact good.uniq _ _ h.1 k.1 v w p q
    · exact False.elim (mixed f g h k v w p q)
    · exact False.elim (mixed g f k h v w q p)
    · rcases h with rfl|rfl|rfl <;> rcases k with rfl|rfl|rfl <;>
        first | rfl | simp only [dart] at p q; grind only

theorem coherent (flags : List Bool) : Coherent (build flags).next (build flags).faces := by
  have base : Coherent 3 (fun t => t = (0,1,2)) := by
    constructor
    · rintro f rfl v h
      simp only [corner] at h; grind only
    · rintro f g rfl rfl _ _ _ _; rfl
  have start : Coherent first.next first.faces :=
    split base (a:=0) (b:=1) (c:=2) rfl (by decide) (by decide) (by decide)
  have run (d : Disk) (h : Good d) (c : Coherent d.next d.faces) :
      Coherent (flags.foldl link d).next (flags.foldl link d).faces := by
    induction flags generalizing d with
    | nil => exact c
    | cons s ts ih =>
      have lo := h.2.1
      have hi := h.2.2.1
      have plain := split c h.2.2.2 (by omega) (by omega) (by omega)
      apply ih _ (link_good h s)
      cases s with
      | false => exact plain
      | true =>
        exact split plain (a:=d.last) (b:=0) (c:=d.next) (.inr (.inr (.inr rfl)))
          (by omega) (by omega) (by omega)
  exact run _ first_good start

noncomputable def lookup (flags : List Bool) (number : Triangle → Nat)
    (fallback : Nat → Nat → Nat) (v w : Nat) := by
  classical
  exact if h : ∃ f ∈ faces flags, dart f v w then number h.choose else fallback v w

theorem lookup_face (flags : List Bool) (number : Triangle → Nat)
    (fallback : Nat → Nat → Nat) (f : Triangle) (hf : f ∈ faces flags)
    (v w : Nat) (edge : dart f v w) :
    lookup flags number fallback v w = number f := by
  classical
  have h : ∃ g ∈ faces flags, dart g v w := ⟨f,hf,edge⟩
  rw [lookup,dite_eq_left h]
  exact congrArg number ((coherent flags).uniq _ _
    ((face_iff _ _).mp h.choose_spec.1) ((face_iff _ _).mp hf) v w h.choose_spec.2 edge)

end Bridge.Chain.Patch
