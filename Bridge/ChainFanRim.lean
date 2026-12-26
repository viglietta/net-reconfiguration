import Bridge.ChainUpperStrain

namespace Bridge.Chain.Cuts.FanPath
open ConvexUnfolding MaskAdapter SectionI SectionI.Fib SectionI.Fib.Hol
open SectionK.RootHelpers TriangleSemantics
open SingleCut

noncomputable section
set_option maxHeartbeats 600000
variable {ι : Type} {d : Problem ι} {x y z w c p q L : Nat} {D : BinaryTarget.Data} {M : Mesh}
    {mask : List Bool} {H : Nat → Rat} {V : Nat → Fin 3 → Point Rat}
    {X Lay : Nat → Triangle Rat} {s B : Rat} {l : List Nat}

structure Boundary (c y : Nat) (l : List Nat) : Prop where
  simple : l.Nodup
  root : c ∈ l
  out : y ∉ l
  candidate : y ∈ G4.candidates c
  supported : ∀ v ∈ l, node c v
  shape : ∀ v ∈ l, v = c ∨ v = L43.baseOf c ∨ G4.isHelper (G4.guardOf c) v = true

variable (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (route : RouteValid M mask (traversal M mask))
    (fine : Precision d p q L)
    (frame : InFrame d D M mask p q H X Lay V s B)
    (up : Upper reg mask p q H Lay)

def openGlue (mask : List Bool) (H : Nat → Rat) (V : Nat → Fin 3 → Point Rat)
    (c y : Nat) (l : List Nat) :=
  let t := fan reg mask H V
  ∀ a ∈ l, ∀ b ∈ outerNb a, b ∉ l → ¬ (a = c ∧ b = y) →
    Glue (vel D M mask t) (lf d D M mask t) (fixed d a) (fixed d b)

include reg route fine frame up

theorem rim (hc : c < 3) (chosen : Boundary c y l) (glue : openGlue reg mask H V c y l) :
    let t := fan reg mask H V
    Rim d (Holonomy.pos (points d p q H)) (vel D M mask t) (lf d D M mask t)
      (ns d p q t) (l.map (fixed d)) c (fixed d y) := by
  intro t
  have root : c ∈ l.map (fixed d) := by
    have m := (fixed_mem d _ _).mpr chosen.root
    rwa [fixed_small d hc] at m
  refine ⟨root,fun h => chosen.out ((fixed_mem ..).mp h),candidate_neighbor reg hc chosen.candidate,
    fixed_nodup d chosen.simple,?_,?_,?_,?_,?_,?_⟩
  · intro v m
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
    rcases chosen.supported a ha with rfl|h
    · exact .inl (fixed_small d hc)
    · rw [fixed_value,ite_eq_right (by omega : ¬ a < 3)]
      exact .inr (by omega)
  · intro v m
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
    exact rotation reg hc (chosen.supported a ha)
  · intro v m w n e
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp n
    exact (same reg _ _).mpr (symmetric hc (chosen.supported a ha) (chosen.supported b hb)
      ((same reg _ _).mp e))
  · intro v m w hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
    exact mixed reg fine hc (chosen.supported a ha) hw
  · intro v m w e off exit other
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
    have existsFixed : ∃ i, fixed d i = w := by
      rw [here_iff] at off
      by_cases small : w < 3
      · exact ⟨w,fixed_small d small⟩
      · refine ⟨w-Padded.count d,?_⟩
        rw [fixed_value,ite_eq_right (by omega : ¬ w-Padded.count d < 3)]
        omega
    obtain ⟨b,rfl⟩ := existsFixed
    apply glue a ha b ((same reg a b).mp e) (fun h => exit (List.mem_map_of_mem h))
    rintro ⟨rfl,rfl⟩
    exact other ⟨fixed_small d hc,rfl⟩
  · intro v m w e n
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp n
    exact internal reg route frame up hc (chosen.supported a ha) (chosen.supported b hb)
      ((same reg _ _).mp e)

omit fine in
theorem curvature (lo : 10 ≤ x) (hi : x < 217) :
    let t := fan reg mask H V
    let g := sample d D M mask p q t [] c (fixed d y)
    g.κ (fixed d x) = gramCycle (upperGrad G4.pt (high d p q H) 0) (fixedPairs x) := by
  intro t g
  rw [← fixed_gram 0 x lo hi G4.pt _ footprint_zero _ (strain reg route frame up)]
  change kap (Holonomy.pos (points d p q H)) (vel D M mask t) (lf d D M mask t) (fixed d x)
    (ns d p q (fan reg mask H V) (fixed d x)) = _
  rw [neighbors,ite_eq_right (by omega : ¬ x < 3)]
  have sum_map (l : List Nat) (f : Nat → Rat) :
      lsum (l.map (fixed d)) f = lsum l (fun w => f (fixed d w)) := by
    induction l with
    | nil => rfl
    | cons a as ih => rw [List.map_cons,lsum_cons,lsum_cons,ih]
  rw [kap,kap,sum_map]
  apply lsum_congr
  intro w _
  rw [at_helper reg (.inl ⟨lo,hi⟩),at_helper reg (.inr ⟨lo,hi⟩)]
  simp only [rotOf,fixed_xy]
  rfl

end
end Bridge.Chain.Cuts.FanPath
