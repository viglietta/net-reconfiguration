import Bridge.FaceCount
import Bridge.InsertedEdges

namespace Bridge.ColumnFaces
open Column

def block (last z : Nat) (split : Bool) : List Triangle :=
  if split then [(1,last,z), (last,0,z+1), (0,z,z+1), (z,last,z+1)]
  else [(1,last,z), (last,0,z)]

def series (last z : Nat) : List Bool → List Triangle
  | [] => [(0,1,last)]
  | split :: tail => block last z split ++ series z (if split then z+2 else z+1) tail

def faces (flags : List Bool) : List Triangle :=
  [(1,2,3),(2,0,3)] ++ series 3 4 flags

def number (flags : List Bool) := 1 + flags.length + flags.count true

theorem count (flags : List Bool) : (faces flags).length = 2 * number flags + 1 := by
  have len (p z : Nat) : (series p z flags).length =
      2 * (flags.length + flags.count true) + 1 := by
    induction flags generalizing p z with
    | nil => simp [series]
    | cons split tail ih =>
      cases split <;> simp [series,block,ih] <;> omega
  rw [faces,List.length_append,len,number]
  simp
  omega

private theorem earlier (d : Disk) (s : Bool) (f : Triangle) (hf : (link d s).faces f)
    (ne : f ≠ (0,1,(link d s).last)) :
    (d.faces f ∧ f ≠ (0,1,d.last)) ∨ f ∈ block d.last d.next s := by
  cases s <;> simp only [block,link,Column.insert,Bool.false_eq_true,ite_false,ite_true,
    List.mem_cons,List.not_mem_nil] at hf ne ⊢ <;> grind only

private theorem descend (flags : List Bool) (d : Disk) (f : Triangle)
    (h : (flags.foldl link d).faces f) :
    (d.faces f ∧ f ≠ (0,1,d.last)) ∨ f ∈ series d.last d.next flags := by
  induction flags generalizing d with
  | nil =>
    by_cases e : f = (0,1,d.last)
    · exact .inr (List.mem_cons.mpr (.inl e))
    · exact .inl ⟨h,e⟩
  | cons s flags ih =>
    rw [series,List.mem_append]
    rcases ih (link d s) h with ⟨hf,ne⟩|right
    · exact (earlier d s f hf ne).imp_right Or.inl
    · cases s <;> exact .inr (.inr right)

theorem listed {flags : List Bool} {f : Triangle} (h : (build flags).faces f) :
    f ∈ faces flags := by
  rcases descend flags first f h with ⟨hf,ne⟩|tail
  · simp only [first,Column.insert] at hf ne
    simp only [faces,List.mem_append,List.mem_cons,List.not_mem_nil]
    grind only
  · exact List.mem_append.mpr (.inr tail)

theorem exact_of_cover {α : Type} [DecidableEq α] {xs ys : List α} (nd : xs.Nodup)
    (cover : xs ⊆ ys) (size : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => rw [List.eq_nil_of_length_eq_zero size.symm]
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have mem := cover (List.mem_cons_self ..)
    refine List.cons_perm_iff_perm_erase.mpr ⟨mem,ih rest ?_ ?_⟩
    · intro y hy
      have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (cover (List.mem_cons_of_mem x hy))
    · rw [List.length_erase]
      simp [mem,← size]

theorem exact_list (flags : List Bool) :
    (faces flags).Nodup ∧ ∀ f, f ∈ faces flags ↔ (build flags).faces f := by
  obtain ⟨xs,nd,mem,len⟩ := face_count flags
  have filled : xs.Perm (faces flags) :=
    exact_of_cover nd (fun {f} h => listed ((mem f).mp h)) (len.trans (count flags).symm)
  exact ⟨filled.nodup nd,fun f => filled.mem_iff.symm.trans (mem f)⟩

theorem distinct (flags : List Bool) : (faces flags).Nodup := (exact_list flags).1

theorem face_iff (flags : List Bool) (f : Triangle) :
    f ∈ faces flags ↔ (build flags).faces f := (exact_list flags).2 f

theorem edge_iff (flags : List Bool) (x y : Nat) :
    (x,y) ∈ InsertedEdges.edges flags ↔ x < y ∧
    ∃ f ∈ faces flags, ∃ g ∈ faces flags, f ≠ g ∧
      corner f x ∧ corner f y ∧ corner g x ∧ corner g y := by
  rw [InsertedEdges.edge_iff]
  simp only [face_iff,ConvexUnfolding.SectionI.H1Cert.Dual.IntEdge]
  constructor
  · rintro ⟨lt,_,f,g,hf,hg,h⟩
    exact ⟨lt,f,hf,g,hg,h⟩
  · rintro ⟨lt,f,hf,g,hg,h⟩
    exact ⟨lt,Nat.ne_of_lt lt,f,g,hf,hg,h⟩

theorem last (flags : List Bool) : (0,1,(build flags).last) ∈ faces flags :=
  listed (built flags).2.2.2

end Bridge.ColumnFaces
