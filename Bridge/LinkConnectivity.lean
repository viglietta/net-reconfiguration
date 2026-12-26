import Bridge.InsertedEdges

namespace Bridge.LinkConnectivity
open ConvexUnfolding.SectionI.H1Cert
open Bridge.Column Bridge.InsertedEdges

def Two (p q r : Prop) := (¬p ∧ q ∧ r) ∨ (p ∧ ¬q ∧ r) ∨ (p ∧ q ∧ ¬r)

variable {α β : Type}
inductive Batches (p : α → Prop) : List α → Prop where
  | empty : Batches p []
  | next {x y z xs} : Two (p x) (p y) (p z) → Batches p xs → Batches p (x::y::z::xs)

namespace Batches
variable {p : α → Prop} {xs ys : List α}

theorem append (a : Batches p xs) (b : Batches p ys) : Batches p (xs ++ ys) := by
  induction a with
  | empty => exact b
  | next t _ ih => exact .next t ih

theorem transfer (f : α → β) (q : β → Prop) (h : Batches p xs)
    (same : ∀ x ∈ xs, q (f x) ↔ p x) : Batches q (xs.map f) := by
  induction h with
  | empty => exact .empty
  | @next x y z xs t _ ih =>
    apply Batches.next
    · rwa [same x (by simp),same y (by simp),same z (by simp)]
    · exact ih (fun u hu => same u (by simp [hu]))

theorem parts {x y z : α} (h : Batches p (x::y::z::xs)) :
    Two (p x) (p y) (p z) ∧ Batches p xs := by
  cases h with
  | next t r => exact ⟨t,r⟩

theorem total (h : Batches p xs) (f : α → Bool) (ok : ∀ x, f x = true ↔ p x) :
    3 * (xs.filter f).length = 2 * xs.length := by
  induction h with
  | empty => rfl
  | @next x y z xs t _ ih =>
    have b (x : α) (no : ¬ p x) : f x = false := Bool.eq_false_iff.mpr (fun y => no ((ok x).mp y))
    rcases t with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩
    · simp [b x u,(ok y).mpr v,(ok z).mpr w]; omega
    · simp [(ok x).mpr u,b y v,(ok z).mpr w]; omega
    · simp [(ok x).mpr u,(ok y).mpr v,b z w]; omega
end Batches

section Step
open Dual
variable {mem : α → Nat → Prop} {T U : α → Prop} {f f1 f2 f3 : α}
    {a b c n : Nat} {K : Nat → Nat → Prop}
    (step : StepGeom mem T U f f1 f2 f3 a b c n)

include step in
private theorem children (t : Two (K a n) (K b n) (K c n)) (x y : α)
    (hx : x = f1 ∨ x = f2 ∨ x = f3) (hy : y = f1 ∨ y = f2 ∨ y = f3) :
    Reach mem K U x y := by
  have v := sg_T'new step
  have h1 := sg_f1 step
  have h2 := sg_f2 step
  have h3 := sg_f3 step
  have ne := sg_ne step
  obtain ⟨_,_,_,_,_,ha,hb,hc,_⟩ := step
  have one : K a n → Reach mem K U f1 f3 := fun k => reach_single
    ⟨v.1,v.2.2,ne.2.2,a,n,Nat.ne_of_lt ha,h1.2.1,h1.1,h3.2.2.1,h3.1,k⟩
  have two : K b n → Reach mem K U f1 f2 := fun k => reach_single
    ⟨v.1,v.2.1,ne.1,b,n,Nat.ne_of_lt hb,h1.2.2.1,h1.1,h2.2.1,h2.1,k⟩
  have three : K c n → Reach mem K U f2 f3 := fun k => reach_single
    ⟨v.2.1,v.2.2,ne.2.1,c,n,Nat.ne_of_lt hc,h2.2.2.1,h2.1,h3.2.1,h3.1,k⟩
  have links : Reach mem K U f1 f2 ∧ Reach mem K U f1 f3 := by
    rcases t with ⟨_,q,r⟩|⟨p,_,r⟩|⟨p,q,_⟩
    · exact ⟨two q,reach_trans (two q) (three r)⟩
    · exact ⟨reach_trans (one p) (reach_symm (three r)),one p⟩
    · exact ⟨two q,one p⟩
  have fromFirst (z : α) (hz : z = f1 ∨ z = f2 ∨ z = f3) : Reach mem K U f1 z := by
    rcases hz with rfl|rfl|rfl
    · exact .refl _
    · exact links.1
    · exact links.2
  exact reach_trans (reach_symm (fromFirst x hx)) (fromFirst y hy)

include step in
theorem expand (t : Two (K a n) (K b n) (K c n)) (prior : Conn mem K T) :
    Conn mem K U := by
  let J := fun g => g = f1 ∨ g = f2 ∨ g = f3
  have source (x : α) (hx : U x) :
      ∃ y, T y ∧ (y = f → J x) ∧ (y ≠ f → x = y) := by
    rcases (sg_T' step x).mp hx with ⟨h,ne⟩|fresh
    · exact ⟨x,h,fun z => (ne z).elim,fun _ => rfl⟩
    · exact ⟨f,sg_Tf step,fun _ => fresh,fun e => (e rfl).elim⟩
  have stay (g h : α) (pg : g ≠ f) (ph : h ≠ f) (e : Adj mem K T g h) :
      Adj mem K U g h :=
    ⟨sg_T'old step _ e.1 pg,sg_T'old step _ e.2.1 ph,e.2.2⟩
  have lift (h : α) (ph : h ≠ f) (e : Adj mem K T f h) :
      ∃ i, J i ∧ Adj mem K U i h := by
    obtain ⟨_,old,_,x,y,ne,xf,yf,xh,yh,k⟩ := e
    obtain ⟨i,fresh,xi,yi⟩ := sg_cover step x y ne xf yf
    have diff : i ≠ h := by
      intro eq
      subst i
      obtain ⟨p,q,r⟩ := sg_old_ne step h old
      exact fresh.elim p (fun h => h.elim q r)
    exact ⟨i,fresh,(sg_T' step i).mpr (.inr fresh),sg_T'old step h old ph,
      diff,x,y,ne,xi,yi,xh,yh,k⟩
  intro x y hx hy
  obtain ⟨i,hi,pi,qi⟩ := source x hx
  obtain ⟨j,hj,pj,qj⟩ := source y hy
  exact reach_lift f J (children step t) stay lift f1 (.inl rfl) (prior i j hi hj)
    x y pi qi pj qj

end Step

section Build
variable {T : Triangle → Prop} {a b c n : Nat} {K : Nat → Nat → Prop}

private theorem insert_conn (good : Dual.Good corner n T) (face : T (a,b,c))
    (ha : a < n) (hb : b < n) (hc : c < n)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (large : 3 ≤ n)
    (t : Two (K a n) (K b n) (K c n)) (prior : Dual.Conn corner K T) :
    Dual.Conn corner K (insert T n (a,b,c)) := by
  apply expand (f := (a,b,c)) (f1 := (a,b,n)) (f2 := (b,c,n)) (f3 := (c,a,n)) _ t prior
  refine ⟨fun _ => Iff.rfl, ?_, ?_, ?_, fun _ => Iff.rfl,
    ha, hb, hc, ab, bc, ca, large, face, good⟩
  all_goals intro u; simp only [corner]; omega

def Keep (K : Nat → Nat → Prop) (e : Edge) := K e.1 e.2

private theorem chain (fs : List Bool) (d : Disk) (ok : Good d)
    (prior : Dual.Conn corner K d.faces) (steps : Batches (Keep K) (series d.last d.next fs)) :
    Dual.Conn corner K (fs.foldl link d).faces := by
  induction fs generalizing d with
  | nil => exact prior
  | cons split fs ih =>
    have new := steps.parts
    obtain ⟨stack,lo,hi,face⟩ := ok
    have plain := insert_conn stack.invariant.1 face (by omega) (by omega) hi
      (by omega) (by omega) (by omega) (by omega) (K := K) new.1 prior
    apply ih (link d split) (link_good ⟨stack,lo,hi,face⟩ split)
    · cases split with
      | false => exact plain
      | true =>
        have mid := stack_insert stack face (by omega) (by omega) hi
          (by omega) (by omega) (by omega) (by omega)
        have upper : insert d.faces d.next (0,1,d.last) (d.last,0,d.next) :=
          .inr (.inr (.inr rfl))
        exact insert_conn mid.invariant.1 upper (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) new.2.parts.1 plain
    · cases split with
      | false => exact new.2
      | true => exact new.2.parts.2

theorem connected (flags : List Bool) (steps : Batches (Keep K) (edges flags)) :
    Dual.Conn corner K (build flags).faces := by
  let S : Triangle → Prop := fun g => g = (0,1,2)
  have geom : Root.Stacked corner 3 S :=
    .base (0,1,2) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  have base : Dual.Conn corner K S := by
    rintro x y (hx : x = _) (hy : y = _)
    rw [hx,hy]
    exact .refl _
  have seed : Dual.Conn corner K first.faces :=
    insert_conn geom.invariant.1 (a := 0) (b := 1) (c := 2) (n := 3) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      steps.parts.1 base
  exact chain flags first first_good seed steps.parts.2

end Build
end Bridge.LinkConnectivity
