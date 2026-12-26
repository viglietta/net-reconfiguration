import Bridge.Plan

namespace Bridge.Plan
open SingleCut.Spokes
variable {ι J : Type} {s m : Nat}

def Row.hit [DecidableEq ι] [DecidableEq J] (r : Row ι J s) (z : Site ι J) (b : Bool) : Bool :=
  decide (r.index = some (z,b))

variable [DecidableEq ι] [DecidableEq J]
theorem Row.hit_iff (r : Row ι J s) (z : Site ι J) (b : Bool) :
    r.hit z b = true ↔ r = .pick z b := by
  cases r <;> simp [Row.hit,Row.index]

namespace Table
variable (row : Fin m → Row ι J s)
  (start : Row.start ∈ List.ofFn row)
  (once : ∀ z b, (List.ofFn row).countP (fun r => r.hit z b) = 1)

include once in
theorem unique_at (z : Site ι J) (b : Bool) :
    ∃ i : Fin m, ∀ e, row e = .pick z b ↔ i = e := by
  have eq : List.ofFn row = (List.finRange m).map row := by
    apply List.ext_getElem <;> simp
  have c := once z b
  rw [eq,List.countP_map,List.countP_eq_length_filter] at c
  obtain ⟨i,only⟩ := List.length_eq_one_iff.mp c
  refine ⟨i, fun e => ?_⟩
  have h := congrArg (fun l : List (Fin m) => e ∈ l) only
  rw [eq_comm (a := i)]
  simpa only [List.mem_filter,List.mem_finRange,true_and,Function.comp_apply,
    Row.hit_iff,List.mem_singleton] using (Iff.of_eq h)

include once in
theorem found (z : Site ι J) (b : Bool) :
    ((List.finRange m).find? (fun e => (row e).hit z b)).isSome = true := by
  obtain ⟨i,p⟩ := unique_at row once z b
  exact List.find?_isSome.mpr ⟨i,List.mem_finRange i, (Row.hit_iff ..).mpr ((p i).mpr rfl)⟩

def lookup (z : Site ι J) (b : Bool) :=
  ((List.finRange m).find? (fun e => (row e).hit z b)).get (found row once z b)

theorem lookup_spec (e : Fin m) (z : Site ι J) (b : Bool) :
    row e = .pick z b ↔ lookup row once z b = e := by
  obtain ⟨i,p⟩ := unique_at row once z b
  have q : (List.finRange m).find? (fun e => (row e).hit z b) = some (lookup row once z b) :=
    (Option.some_get (found row once z b)).symm
  have bit := List.find?_some q
  have same := (p (lookup row once z b)).mp ((Row.hit_iff ..).mp bit)
  exact (p e).trans (by rw [same])

def ofRows : Table ι J s m where
  row := row
  edge := lookup row once
  spec := lookup_spec row once
  start := List.mem_ofFn.mp start

end Table
end Bridge.Plan
