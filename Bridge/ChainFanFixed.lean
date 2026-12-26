import Bridge.ChainFanMembers

namespace Bridge.Chain.Cuts.FanPath
open ConvexUnfolding MaskAdapter SectionI SectionI.Fib SectionI.Fib.Hol
open Patch ColumnFaces SingleCut

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
variable {ι : Type} {d : Problem ι} {x y z w c : Nat} {D : BinaryTarget.Data} {M : Mesh}
    {mask : List Bool} {H : Nat → Rat} {V : Nat → Fin 3 → TriangleSemantics.Point Rat}
    {external : Nat → List Nat}

def back (c : Nat) := if c = 0 then ST.E0 else if c = 1 then ST.E1.tail.dropLast else ST.E2.tail

def clear (x y : Nat) := ¬ (x < 3 ∧ y = start x)

instance (x y : Nat) : Decidable (clear x y) := by unfold clear; infer_instance

private def trace (c : Nat) : Nat → List Nat → Nat → Bool
  | x, [], y => decide (clear y c ∧ clear c x ∧ ST.lfX y c = ST.lfX c x)
  | x, z::zs, y => decide (clear z c ∧ clear c x ∧ ST.lfX z c = ST.lfX c x) && trace c z zs y

private theorem trace_verified (hc : c < 3) : trace c (finish c) (back c) (start c) = true := by
  have cs : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases cs with rfl|rfl|rfl <;> decide +kernel

private theorem read_trace (xs : List Nat) (h : trace c x xs y = true) :
    via (fun a b => clear b c ∧ clear c a ∧ ST.lfX b c = ST.lfX c a) x xs y := by
  induction xs generalizing x with
  | nil => rw [via]; exact of_decide_eq_true h
  | cons v vs ih =>
    rw [trace,Bool.and_eq_true] at h
    exact ⟨of_decide_eq_true h.1,ih h.2⟩

theorem ends (hc : c < 3) : start c < 3 ∧ finish c < 3 ∧ start c ≠ finish c ∧
    start c ≠ c ∧ finish c ≠ c := by
  have cs : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases cs with rfl|rfl|rfl <;> decide

theorem back_data (hc : c < 3) : (back c).Nodup ∧ (∀ i ∈ back c, 3 ≤ i ∧ i < 217) ∧
    (∀ y ∈ G4.candidates c, y ∈ back c) ∧
    (∀ y ∈ back c, 10 ≤ y → c ∈ DF.nbF y) := by
  let ok (i : Nat) := decide (back i |>.Nodup) &&
    (back i).all (fun z => decide (3 ≤ z ∧ z < 217 ∧ (10 ≤ z → i ∈ DF.nbF z))) &&
    (G4.candidates i).all (fun z => (back i).contains z)
  have h : ok c = true := by
    have cs : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases cs with rfl|rfl|rfl <;> unfold ok <;> decide +kernel
  simp only [ok,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  exact ⟨h.1.1,fun i hi => ⟨(h.1.2 i hi).1,(h.1.2 i hi).2.1⟩,h.2,
    fun y hy => (h.1.2 y hy).2.2⟩

variable (reg : RegisteredPatch.Body D M (Sequence.flags d) id)

def fallback (mask : List Bool) (x y : Nat) :=
  outerAddr reg mask (ST.lfX (unfix d x) (unfix d y))

abbrev data (mask : List Bool) (H : Nat → Rat) (V : Nat → Fin 3 → TriangleSemantics.Point Rat)
    (external : Nat → List Nat) := table d H V external (fallback reg mask)

theorem outside (h : clear x y) :
    lf d D M mask (data reg mask H V external) (fixed d x) (fixed d y) =
      outerAddr reg mask (ST.lfX x y) := by
  have off : ¬ ∃ f ∈ faces (Sequence.flags d), dart f (fixed d x) (fixed d y) := by
    rintro ⟨f,hf,e⟩
    have a := (coherent _).below _ ((face_iff _ _).mp hf) _ (endpoints e).1
    have b := (coherent _).below _ ((face_iff _ _).mp hf) _ (endpoints e).2
    rw [Column.size,fixed_value] at a b
    have count := Sequence.flags_count d
    have u : x < 3 := by split at a <;> omega
    have v : y < 3 := by split at b <;> omega
    rw [fixed_small d u,fixed_small d v] at e
    rcases locate _ u hf e with eq|mem
    · exact h ⟨u,eq⟩
    · exact (Nat.not_le_of_lt v) ((source_simple _ _).2 y mem)
  rw [lf,lookup,dite_eq_right off]
  change outerAddr reg mask (ST.lfX (unfix d (fixed d x)) (unfix d (fixed d y))) = _
  rw [unfix_fixed,unfix_fixed]

theorem at_helper (h : (10 ≤ x ∧ x < 217) ∨ (10 ≤ y ∧ y < 217)) :
    lf d D M mask (data reg mask H V external) (fixed d x) (fixed d y) =
      outerAddr reg mask (DF.lfE x y) := by
  rw [outside reg,ST.lfX_fixed x y h]
  rintro ⟨a,rfl⟩
  have := (ends a).1
  omega

def rootList (d : Problem ι) (c : Nat) :=
  start c :: (source (Sequence.flags d) c ++ finish c :: (back c).map (fixed d))

theorem ordered (hc : c < 3) :
    Cyclic (lf d D M mask (data reg mask H V external)) c (rootList d c) := by
  let ℓ := lf d D M mask (data reg mask H V external)
  let R := fun a b => ℓ b c = ℓ c a
  have outside' (a b : Nat) (h : clear a b) : ℓ (fixed d a) (fixed d b) =
      outerAddr reg mask (ST.lfX a b) := outside reg h
  have h : via R (fixed d (finish c)) ((back c).map (fixed d)) (fixed d (start c)) := by
    apply map (read_trace _ (trace_verified hc))
    rintro a b ⟨u,v,e⟩
    have x := outside' _ _ u
    have y := outside' _ _ v
    rw [fixed_small d hc,e] at x
    rw [fixed_small d hc] at y
    exact x.trans y.symm
  rw [fixed_small d (ends hc).1,fixed_small d (ends hc).2.1] at h
  exact cycle _ _ (join (through _ _ _ hc) h)

end
end Bridge.Chain.Cuts.FanPath
