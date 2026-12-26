import Bridge.Column

namespace Bridge.InsertedEdges
open ConvexUnfolding.SectionI.H1Cert
open Bridge.Column

abbrev Edge := Nat × Nat

def triple (a b c n : Nat) : List Edge := [(a,n), (b,n), (c,n)]

structure Tracks (T : Triangle → Prop) (es : List Edge) : Prop where
  distinct : es.Nodup
  exact_list : ∀ x y, (x,y) ∈ es ↔ x < y ∧ Dual.IntEdge corner T x y

variable {T : Triangle → Prop} {es : List Edge} {a b c n : Nat}

theorem Tracks.add (prior : Tracks T es) (old : Dual.Good corner n T)
    (face : T (a,b,c)) (ha : a < n) (hb : b < n) (hc : c < n)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (large : 3 ≤ n) :
    Tracks (insert T n (a,b,c)) (es ++ triple a b c n) := by
  have step : Dual.StepGeom corner T (insert T n (a,b,c))
      (a,b,c) (a,b,n) (b,c,n) (c,a,n) a b c n := by
    refine ⟨fun _ => Iff.rfl, ?_, ?_, ?_, fun _ => Iff.rfl,
      ha, hb, hc, ab, bc, ca, large, face, old⟩
    all_goals intro u; simp only [corner]; omega
  constructor
  · refine List.nodup_append.mpr ⟨prior.distinct, ?_, ?_⟩
    · simp [triple,ab,bc,Ne.symm ca]
    · rintro ⟨i,j⟩ mem v hit rfl
      have lt := (Dual.ie_lt old ((prior.exact_list i j).mp mem).2).2
      simp [triple,Nat.ne_of_lt lt] at hit
  · intro x y
    rw [List.mem_append,prior.exact_list]
    by_cases e : y = n
    · subst y
      have no : ¬ Dual.IntEdge corner T x n := fun h =>
        (Nat.lt_irrefl n) (Dual.ie_lt old h).2
      have atNew : Dual.IntEdge corner (insert T n (a,b,c)) x n ↔
          (x = a ∨ x = b ∨ x = c) :=
        (Iff.intro Dual.ie_symm Dual.ie_symm).trans (Dual.sg_ie_new step x)
      rw [atNew]
      simp only [triple,List.mem_cons,List.not_mem_nil,Prod.mk.injEq]
      grind only
    · by_cases f : x = n
      · subst x
        have no : ¬ Dual.IntEdge corner T n y := fun h =>
          (Nat.lt_irrefl n) (Dual.ie_lt old h).1
        rw [Dual.sg_ie_new step]
        simp [triple,e,no]
        omega
      · rw [Dual.sg_ie_old step _ _ f e]
        simp [triple,e]

theorem seed : Tracks first.faces (triple 0 1 2 3) := by
  let S : Triangle → Prop := fun g => g = (0,1,2)
  have geom : Root.Stacked corner 3 S :=
    .base (0,1,2) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  have empty : Tracks S [] := by
    refine ⟨List.nodup_nil, fun x y => ⟨by simp, ?_⟩⟩
    rintro ⟨_,_,f,g,hf,hg,ne,_⟩
    exact False.elim (ne (Eq.trans hf (Eq.symm hg)))
  exact empty.add geom.invariant.1 (a := 0) (b := 1) (c := 2) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def block (last next : Nat) (split : Bool) :=
  triple 0 1 last next ++
    if split then triple last 0 next (next+1) else []

theorem Tracks.linked {d : Disk} (prior : Tracks d.faces es) (ok : Good d) (split : Bool) :
    Tracks (link d split).faces (es ++ block d.last d.next split) := by
  obtain ⟨history,low,high,face⟩ := ok
  have plain := prior.add history.invariant.1 face (by omega) (by omega) high
    (by omega) (by omega) (by omega) (by omega)
  cases split with
  | false => simpa [block,link] using plain
  | true =>
    have mid := stack_insert history face (by omega) (by omega) high
      (by omega) (by omega) (by omega) (by omega)
    have upper : insert d.faces d.next (0,1,d.last) (d.last,0,d.next) :=
      .inr (.inr (.inr rfl))
    have plus := plain.add mid.invariant.1 upper (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    simpa [block,link] using plus

def series (last next : Nat) : List Bool → List Edge
  | [] => []
  | split :: fs =>
    block last next split ++ series next (if split then next+2 else next+1) fs

theorem Tracks.chain (flags : List Bool) {d : Disk} (prior : Tracks d.faces es) (ok : Good d) :
    Tracks (flags.foldl link d).faces (es ++ series d.last d.next flags) := by
  induction flags generalizing d es with
  | nil => simpa [series] using prior
  | cons split fs ih =>
    have step := ih (prior.linked ok split) (link_good ok split)
    rw [List.foldl_cons,series,← List.append_assoc]
    cases split <;> exact step

def edges (flags : List Bool) : List Edge :=
  triple 0 1 2 3 ++ series 3 4 flags

theorem tracks (flags : List Bool) : Tracks (build flags).faces (edges flags) :=
  seed.chain flags first_good

theorem edge_iff (flags : List Bool) (x y : Nat) :
    (x,y) ∈ edges flags ↔ x < y ∧ Dual.IntEdge corner (build flags).faces x y :=
  (tracks flags).exact_list x y

theorem distinct (flags : List Bool) : (edges flags).Nodup :=
  (tracks flags).distinct

theorem length (flags : List Bool) :
    (edges flags).length = 3 * (1 + flags.length + flags.count true) := by
  have run (p n : Nat) : (series p n flags).length = 3*(flags.length + flags.count true) := by
    induction flags generalizing p n with
    | nil => simp [series]
    | cons split fs ih =>
      cases split <;> simp [series,block,triple,ih] <;> omega
  rw [edges,List.length_append,run]
  simp [triple]
  omega

end Bridge.InsertedEdges
