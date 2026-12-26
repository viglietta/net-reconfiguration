import Bridge.ChainPatch
import ConvexUnfolding.Polyhedron.Source.SourceComparisonTransfer

namespace Bridge.Roof
open SingleCut ConvexUnfolding ConvexUnfolding.SectionC
open SectionE.SourceComparisonBounds SourceReferenceGradients SourceReferenceCurvature
open SourcePlacement DyadicBounds Lean.Grind
open Bridge.Chain Bridge.Chain.Patch Padded

def zone (s : Sample) : Prop :=
  centerY/2 < s.1 ∧ s.1 ≤ centerY ∧ 0 < s.2 ∧ s.2 ≤ radius 353

theorem blend (a : Sample) (y u : Rat) (hy : 0 < y) (hlt : y < a.1)
    (low : 0 ≤ a.2) (high : a.2 ≤ radius 353) (pos : 0 < u) (bound : u ≤ radius 353) :
    0 < (lift a y u).2 ∧ (lift a y u).2 ≤ radius 353 := by
  have ha : 0 < a.1 := by grind only
  have hl : 0 < y/a.1 := Rat.mul_pos hy (Rat.inv_pos.mpr ha)
  have hu : y/a.1 < 1 := (Rat.div_lt_iff ha).mpr (by grind only)
  have b : 0 < 1-y/a.1 := by grind only
  have p := Rat.mul_nonneg (Rat.le_of_lt hl) low
  have q := Rat.mul_pos b pos
  have h := Rat.mul_le_mul_of_nonneg_left high (Rat.le_of_lt hl)
  have k := Rat.mul_le_mul_of_nonneg_left bound (Rat.le_of_lt b)
  simp only [lift]
  grind only

theorem height (p : Nat) (z : Rat) (x : Sample) (xs : List Sample)
    (scale : 0 < z ∧ z ≤ 1) (hy : 0 < x.1) (lo : 6*radius p < x.1*x.2)
    (tail : 0 ≤ moment xs) (hi : moment (x::xs) ≤ centerY*(3*radius 600)) :
    0 < z*c p (x::xs) ∧ z*c p (x::xs) ≤ radius 353 := by
  have top : centerY*(3*radius 600) ≤ 2 := by decide +kernel
  have up := Rat.le_trans hi top
  obtain ⟨_,b,h,_⟩ := accuracy hy lo tail up
  have nonneg := Rat.le_trans b (Rat.le_of_lt h)
  have limit : centerY*(3*radius 600) ≤ 2*radius 353*radius 353 := by decide +kernel
  have hh := (c_error p (x::xs) (by rw [moment_cons]; have := radius_pos p; grind only) up).2.1
  have lk : c p (x::xs) ≤ radius 353 := by
    by_cases t : radius 353 < c p (x::xs)
    · have tt := Rat.mul_lt_mul_of_pos_left t (radius_pos 353)
      have ts := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt t) nonneg
      grind only
    · grind only
  exact ⟨Rat.mul_pos scale.1 (by grind only),
    Rat.le_trans (by simpa only [Rat.one_mul] using
      Rat.mul_le_mul_of_nonneg_right scale.2 nonneg) lk⟩

theorem draws (p : Nat) (z : Rat) (a : Sample) (xs : List Sample)
    (hz : 0 < z ∧ z ≤ 1) (ha : 0 ≤ a.2 ∧ a.2 ≤ radius 353)
    (ho : YOrder a xs) (lo : ∀ x ∈ xs, 6*radius p < x.1*x.2)
    (hi : moment xs ≤ centerY*(3*radius 600)) :
    ∀ b ∈ draw p z a xs, 0 < b.2 ∧ b.2 ≤ radius 353 := by
  induction xs generalizing a with
  | nil => simp [draw]
  | cons x xs ih =>
    have h := lo x List.mem_cons_self
    have hp := radius_pos p
    have tail := fun v (m : v ∈ xs) => lo v (List.mem_cons_of_mem x m)
    have part : 0 ≤ moment xs := by
      clear ih ha ho hi lo
      induction xs with
      | nil => exact Rat.le_refl
      | cons v vs rest =>
        have x1 := tail v List.mem_cons_self
        have x2 := rest (fun b hb => tail b (List.mem_cons_of_mem _ hb))
        rw [moment_cons]
        grind only
    have y := yorder_positive x xs ho.2
    obtain ⟨pos,small⟩ := height p z x xs hz y h part hi
    obtain ⟨u,v⟩ := blend a _ _ y ho.1 ha.1 ha.2 pos small
    intro b hb
    rw [draw] at hb
    rcases List.mem_cons.mp hb with rfl|mem
    · exact ⟨u,v⟩
    · rw [moment_cons] at hi
      exact ih _ ⟨Rat.le_of_lt u,v⟩ (by cases xs <;> exact ho.2) tail (by grind only) _ mem

noncomputable section
variable {ι : Type} (d : Problem ι) {p q L : Nat}

theorem compression (h : Precision d p q L) : 0 < scale q ∧ scale q ≤ 1 := by
  have b := radius_mono 1 q (by have := h.scale; omega)
  have c : radius 1 < 1 := by decide +kernel
  have a := radius_pos q
  unfold scale
  grind only

theorem all (h : Precision d p q L) (s : Sample) (mem : s ∈ samples d p (scale q)) : zone s := by
  have prec : 1000+2*count d ≤ p := by have := h.fine; omega
  obtain ⟨ord,low,_⟩ := budget d h.two prec
  have lim := grid_moment p centerY ((column d).map (targetMass d)) (by
    intro k hk
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hk
    exact Rat.le_trans (Rat.le_of_lt (unit_pos d)) (minimum d v hv))
  rw [total] at lim
  have heights := draws _ _ _ _ (compression d h) ⟨Rat.le_refl,radius_nonneg _⟩ ord low lim _ mem
  have card : ((column d).map (targetMass d)).length ≤ 2^(2*count d) := by
    rw [List.length_map]
    exact Nat.le_trans (size d) (Nat.le_trans (by omega : count d ≤ 2*count d)
      (Nat.le_of_lt Nat.lt_two_pow_self))
  have ym : s.1 ∈ (samples d p (scale q)).map Prod.fst := List.mem_map_of_mem mem
  rw [samples,draw_y] at ym
  obtain ⟨x,m,e⟩ := List.mem_map.mp ym
  obtain ⟨l,u,_⟩ := grid_ordinate _ _ _ m
  rw [e] at l u
  have a := Chain.fine prec card
  have b : radius 1000 < centerY/2 := by decide +kernel
  exact ⟨by grind only,u,heights⟩

theorem column_zone (h : Precision d p q L) {v : Point d} (m : v ∈ column d) :
    zone (source d p q v) := by
  obtain ⟨a,b,cs,eq,_⟩ := read d h v m
  rw [source,eq]
  apply all d h
  change b ∈ samples d p (scale q)
  have hit : b ∈ (window d p q v).drop 1 := by rw [eq]; simp
  unfold window line at hit
  rw [List.drop_drop,List.drop_succ_cons] at hit
  exact List.mem_of_mem_drop hit
end
end Bridge.Roof
