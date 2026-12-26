import Bridge.ChainFanData

namespace Bridge.Chain.Cuts.FanPath
open ConvexUnfolding MaskAdapter SectionI SectionI.Fib SectionI.Fib.Hol
open SectionK.RootCutGeometry TriangleSemantics
open Patch ColumnFaces SingleCut

noncomputable section
set_option maxHeartbeats 600000
variable {ι : Type} {d : Problem ι} {x y z w c p q L : Nat} {D : BinaryTarget.Data} {M : Mesh}
    {mask : List Bool} {H : Nat → Rat} {V : Nat → Fin 3 → Point Rat}
    {X Lay : Nat → Triangle Rat} {s B : Rat}

private theorem cycle_map {l : List Nat} {ℓ : Nat → Nat → Nat}
    (f : Nat → Nat) (r : Nat → Nat)
    (a : ∀ j, ℓ (f x) (f j) = r (DF.lfE x j))
    (b : ∀ j, ℓ (f j) (f x) = r (DF.lfE j x))
    (cyc : Cyclic DF.lfE x l) : Cyclic ℓ (f x) (l.map f) := by
  have rot : rot1 (l.map f) = (rot1 l).map f := by cases l <;> simp [rot1]
  have zip (u v : List Nat) :
      (u.map f).zip (v.map f) = (u.zip v).map (fun q => (f q.1,f q.2)) := by
    induction u generalizing v with
    | nil => simp
    | cons z zs ih => cases v <;> simp [ih]
  intro t ht
  rw [rot,zip] at ht
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
  exact (b _).trans ((congrArg r (cyc _ hk)).trans (a _).symm)

variable (reg : RegisteredPatch.Body D M (Sequence.flags d) id)

theorem rotation (hc : c < 3) (hx : node c x) :
    let t := fan reg mask H V
    let l := ns d p q t (fixed d x)
    l.Nodup ∧ Cyclic (lf d D M mask t) (fixed d x) l := by
  dsimp only
  rw [neighbors]
  rcases hx with rfl|⟨a,b⟩
  · rw [ite_eq_left hc,fixed_small d hc]
    exact ⟨root_simple d hc,ordered reg hc⟩
  · rw [ite_eq_right (by omega : ¬ x < 3)]
    obtain ⟨nd,cyc,_⟩ := DF.fixed_disk x a b
    exact ⟨fixed_nodup d nd,cycle_map (fixed d) (outerAddr reg mask)
      (fun _ => at_helper reg (.inl ⟨a,b⟩)) (fun _ => at_helper reg (.inr ⟨a,b⟩)) cyc⟩

theorem candidate_neighbor (hc : c < 3) (hy : y ∈ G4.candidates c) :
    fixed d y ∈ ns d p q (fan reg mask H V) c := by
  have m : fixed d y ∈ ns d p q (fan reg mask H V) (fixed d c) := by
    rw [same,outerNb,ite_eq_left hc]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((back_data hc).2.2.1 _ hy))
  rwa [fixed_small d hc] at m

theorem sides (route : RouteValid M mask (traversal M mask)) (fine : Precision d p q L)
    (frame : InFrame d D M mask p q H X Lay V s B) (locked : (frameOf reg).Locked mask)
    (hc : c = 0 ∨ c = 1 ∨ c = 2) (hy : y ∈ G4.candidates c) :
    let t := fan reg mask H V
    let ℓ := lf d D M mask t
    let P := Holonomy.pos (points d p q H)
    ℓ c (fixed d y) ≠ ℓ (fixed d y) c ∧
      ∃ u v, CutSide D M mask Lay P (ℓ c (fixed d y)) c (fixed d y) 150 u ∧
        CutSide D M mask Lay P (ℓ (fixed d y) c) (fixed d y) c 150 v := by
  intro t ℓ P
  have up := upper reg route fine frame locked
  obtain ⟨h,j,_,_,_,_,left,right⟩ := candidate_geometry 1 c y hc hy
  obtain ⟨_,_,i,hi,k,hk,ne⟩ := candidate_face_indices 1 c y hc hy
  have map1 : ℓ (fixed d c) (fixed d y) = _ :=
    at_helper reg (.inr ⟨h,j⟩)
  have map2 : ℓ (fixed d y) (fixed d c) = _ :=
    at_helper reg (.inl ⟨h,j⟩)
  obtain ⟨u,hu⟩ := outer_side reg route up i hi left
  obtain ⟨v,hv⟩ := outer_side reg route up k hk right
  rw [fixed_small d (show c < 3 by omega)] at map1 map2 hu hv
  rw [map1,map2]
  exact ⟨fun eq => ne (outer_inj reg route (by omega) (by omega) eq),u,v,hu,hv⟩

end
end Bridge.Chain.Cuts.FanPath
