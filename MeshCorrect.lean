import MeshDepth

namespace Mesh
open Bloom Bloom.Search Bloom.Search.Binary
variable {n e : Nat} {a : Data n e} {cut : Fin e → Bool} {d : Depth n}
    {p : Packet n} {edge : Fin n → Fin e}

theorem select_one (f : Fin e → Word) (g : Fin e → Bool) (i : Fin e)
    (k : ∀ j, g j = true ↔ j = i) :
    ((List.finRange e).flatMap (fun j => if g j then f j else [])) = f i := by
  have pick (l : List (Fin e)) (nd : l.Nodup) (hi : i ∈ l) :
      (l.flatMap fun j => if g j then f j else []) = f i := by
    induction l with
    | nil => contradiction
    | cons a l ih =>
      rw [List.nodup_cons] at nd
      rw [List.flatMap_cons]
      by_cases eq : a = i
      · subst a
        rw [ite_eq_left ((k i).mpr rfl)]
        have empty : (l.flatMap fun j => if g j then f j else []) = [] := by
          apply List.flatMap_eq_nil_iff.mpr
          intro j hj
          exact ite_eq_right fun eq => nd.1 ((k j).mp eq ▸ hj)
        rw [empty,List.append_nil]
      · rw [ite_eq_right (mt (k a).mp eq),List.nil_append]
        exact ih nd.2 ((List.mem_cons.mp hi).resolve_left (Ne.symm eq))
  exact pick _ (List.nodup_finRange _) (List.mem_finRange _)

theorem output_eq (asgn : Assignment a cut p edge)
    (g : ∀ j i, a.incoming cut d j i = true ↔ i = edge j)
    (par : ∀ j, p.tree.parent j = a.parent d (edge j)) :
    a.output cut d = Target.code p a.vertices := by
  have joints (j : Fin n) :
      ((List.finRange e).flatMap fun i =>
        if a.incoming cut d j i then a.payload d i else []) =
        hingeWord ((extract p).joints j) := by
    rw [select_one (a.payload d) (a.incoming cut d j) (edge j) (g j),
      asgn.pins,par]
    rfl
  rw [Data.output,Data.header,← asgn.planes]
  simp only [joints]
  rfl

def levels (p : Packet n) : Depth n := fun f => (p.tree.path f).length

theorem levels_bound (f : Fin (n+1)) : levels p f ≤ n := by
  simpa [levels] using (p.tree.once f).length_le_card

theorem directed (asgn : Assignment a cut p edge) (j : Fin n) :
    a.child (levels p) (edge j) = j.succ ∧
    p.tree.parent j = a.parent (levels p) (edge j) ∧
    levels p (a.left (edge j)) ≠ levels p (a.right (edge j)) := by
  have lt : levels p (p.tree.parent j) < levels p j.succ := by
    simp [levels,p.tree.step]
  have opp := not_lt_of_ge (le_of_lt lt)
  rcases asgn.incidence j with ⟨h,k⟩|⟨h,k⟩
  · simp [Data.child,Data.up,Data.parent,h,k,lt,ne_of_lt lt]
  · simp [Data.child,Data.up,Data.parent,h,k,opp,ne_of_gt lt]

theorem iff_active (asgn : Assignment a cut p edge) (j : Fin n) (i : Fin e) :
    (cut i = false ∧ a.child (levels p) i = j.succ) ↔ i = edge j := by
  constructor
  · rintro ⟨ret,h⟩
    obtain ⟨l,rfl⟩ := (asgn.retained i).mp ret
    rw [(directed asgn l).1] at h
    rw [Fin.succ_injective _ h]
  · rintro rfl
    exact ⟨(asgn.retained _).mpr ⟨j,rfl⟩,(directed asgn j).1⟩

theorem from_assignment (asgn : Assignment a cut p edge) :
    Good a cut (levels p) ∧ a.output cut (levels p) = Target.code p a.vertices := by
  constructor
  · refine good_iff.mpr ⟨by simp [levels,p.tree.root],?_,fun j => ⟨edge j,iff_active asgn j⟩⟩
    intro i h
    obtain ⟨j,rfl⟩ := (asgn.retained i).mp h
    exact (directed asgn j).2.2
  · refine output_eq asgn ?_ fun j => (directed asgn j).2.1
    intro j i
    simp only [Data.incoming,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
    exact iff_active asgn j i

theorem checker_iff (P : Word → Prop) :
    (∃ b : Grid n, Good a cut (rank b) ∧ P (a.output cut (rank b))) ↔
    ∃ p, Layout a cut p ∧ P (Target.code p a.vertices) := by
  constructor
  · rintro ⟨b,h,k⟩
    obtain ⟨p,j,z,i,t⟩ := rooted h (rank_le b)
    rw [output_eq z i t] at k
    exact ⟨p,⟨j,z⟩,k⟩
  · rintro ⟨p,⟨j,z⟩,k⟩
    obtain ⟨b,h⟩ := rank_surjective _ (levels_bound (p:=p))
    obtain ⟨ok,eq⟩ := from_assignment z
    exact ⟨b,by rw [h,eq]; exact ⟨ok,k⟩⟩

end Mesh
