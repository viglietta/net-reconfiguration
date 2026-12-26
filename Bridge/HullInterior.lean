import Bridge.HullLabels

namespace Bridge.HullLinks
open Column ColumnFaces HullRows RegisteredPatch
open ConvexUnfolding BinaryTarget SectionI Val
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000

abbrev Here (fs : List Bool) (v x y : Nat) := Con.sortLabel (v,x,y) ∈ allLabels fs id
abbrev Closed (fs : List Bool) (v : Nat) := ∃ c, LinkCycle (allLabels fs id) v c

variable {fs : List Bool} {a b x y z v : Nat}

theorem local_face (mem : (a,b,z) ∈ faces fs) (eq : Perm3 v x y a b z) :
    Here fs v x y :=
  List.mem_append.mpr (.inl (List.mem_map.mpr
    ⟨_,mem,(sortLabel_perm3 _ _ _ _ _ _ eq).symm⟩))

theorem close (c : List Nat) (len : 3 ≤ c.length) (nd : c.Nodup) (off : v ∉ c)
    (chain : ChainR (Here fs v) c)
    (last : Here fs v (c.getD (c.length-1) 0) (c.getD 0 0)) : Closed fs v := by
  refine ⟨c,len,nd,off,?_⟩
  intro i hi
  rw [sort3_eq_sortLabel,nxt]
  split
  next hm => exact chainR_get _ _ chain i hm
  next hm => rw [show i = c.length-1 by omega]; exact last

private theorem following (tail : List Bool) (sub : series z b tail ⊆ faces fs) :
    Here fs z 0 1 ∨ (Here fs z 0 b ∧ Here fs z b 1) ∨
      (Here fs z 0 (b+1) ∧ Here fs z (b+1) b ∧ Here fs z b 1) := by
  cases tail with
  | nil =>
    exact .inl (local_face (sub (List.mem_cons_self ..)) (by simp [Perm3]))
  | cons s tail =>
    have right : (1,z,b) ∈ faces fs := sub (by cases s <;> simp [series,block])
    cases s with
    | false =>
      have left : (z,0,b) ∈ faces fs := sub (by simp [series,block])
      exact .inr (.inl ⟨local_face left (by simp [Perm3]),local_face right (by simp [Perm3])⟩)
    | true =>
      have left : (z,0,b+1) ∈ faces fs := sub (by simp [series,block])
      have mid : (b,z,b+1) ∈ faces fs := sub (by simp [series,block])
      exact .inr (.inr ⟨local_face left (by simp [Perm3]),local_face mid (by simp [Perm3]),
        local_face right (by simp [Perm3])⟩)

private theorem ordinary (s : Bool) (tail : List Bool) (low : 1 < a) (lt : a < z)
    (sub : series a z (s::tail) ⊆ faces fs) : Closed fs z := by
  have right : (1,a,z) ∈ faces fs := sub (by cases s <;> simp [series,block])
  have ra : Here fs z 1 a := local_face right (by simp [Perm3])
  have stop := following (fs := fs) (z := z) (b := if s then z+2 else z+1)
    tail (fun _ h => sub (List.mem_append.mpr (.inr h)))
  cases s with
  | false =>
    have left : (a,0,z) ∈ faces fs := sub (by simp [series,block])
    have la : Here fs z a 0 := local_face left (by simp [Perm3])
    simp only [Bool.false_eq_true,ite_false] at stop
    rcases stop with final|⟨p,q⟩|⟨p,q,r⟩
    · exact close [1,a,0] (by simp) (by simp; omega) (by simp; omega)
        ⟨ra,la,trivial⟩ final
    · exact close [1,a,0,z+1] (by simp) (by simp; omega) (by simp; omega)
        ⟨ra,la,p,trivial⟩ q
    · exact close [1,a,0,z+2,z+1] (by simp) (by simp; omega) (by simp; omega)
        ⟨ra,la,p,q,trivial⟩ r
  | true =>
    have mid : (z,a,z+1) ∈ faces fs := sub (by simp [series,block])
    have left : (0,z,z+1) ∈ faces fs := sub (by simp [series,block])
    have m : Here fs z a (z+1) := local_face mid (by simp [Perm3])
    have l : Here fs z (z+1) 0 := local_face left (by simp [Perm3])
    simp only [ite_true] at stop
    rcases stop with final|⟨p,q⟩|⟨p,q,r⟩
    · exact close [1,a,z+1,0] (by simp) (by simp; omega) (by simp; omega)
        ⟨ra,m,l,trivial⟩ final
    · exact close [1,a,z+1,0,z+2] (by simp) (by simp; omega) (by simp; omega)
        ⟨ra,m,l,p,trivial⟩ q
    · exact close [1,a,z+1,0,z+3,z+2] (by simp) (by simp; omega) (by simp; omega)
        ⟨ra,m,l,p,q,trivial⟩ r

private theorem extra (tail : List Bool) (low : 1 < a) (lt : a < z)
    (sub : series a z (true::tail) ⊆ faces fs) : Closed fs (z+1) := by
  have left : (a,0,z+1) ∈ faces fs := sub (by simp [series,block])
  have mid : (0,z,z+1) ∈ faces fs := sub (by simp [series,block])
  have right : (z,a,z+1) ∈ faces fs := sub (by simp [series,block])
  apply close [0,z,a] (by simp) (by simp; omega) (by simp; omega)
  · exact ⟨local_face mid (by simp [Perm3]),local_face right (by simp [Perm3]),trivial⟩
  · exact local_face left (by simp [Perm3,List.getD])

private theorem inductive_links (tail : List Bool) (low : 1 < a) (lt : a < z)
    (sub : series a z tail ⊆ faces fs) (start : z ≤ v)
    (stop : v < z + tail.length + tail.count true) : Closed fs v := by
  induction tail generalizing a z with
  | nil => simp at stop; omega
  | cons s tail ih =>
    by_cases eq : v = z
    · subst v; exact ordinary s tail low lt sub
    have rest : series z (if s then z+2 else z+1) tail ⊆ faces fs :=
      fun _ h => sub (List.mem_append.mpr (.inr h))
    cases s with
    | false =>
      simp at stop
      exact ih (by omega) (by simp) rest (by simp; omega) (by simp; omega)
    | true =>
      by_cases next : v = z+1
      · subst v; exact extra tail low lt sub
      simp at stop
      exact ih (by omega) (by simp) rest (by simp; omega) (by simp; omega)

theorem interior (fs : List Bool) (v : Nat) (lo : 3 ≤ v)
    (hi : v < ColumnFaces.number fs + 3) : Closed fs v :=
  inductive_links (a := 2) (z := 3) (false::fs) (by decide) (by decide)
    (fun _ h => h) lo (by simp; unfold ColumnFaces.number at hi; omega)

end Bridge.HullLinks
