import Bridge.ChainHelperGrad

namespace Bridge.Chain.Cuts.FanPath
open ConvexUnfolding MaskAdapter TriangleSemantics
open SectionC.FixedGuardData (guardVertex)
open SectionI SectionI.Ext SectionI.Fib SectionI.H1Cert
open SectionJ.Registered SectionK.RootHelpers
open SingleCut
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 17000
variable {n : Nat} (I : Instance n) (p q N H : Nat) {c z y v : Nat}

theorem profile (hc : c < 3) :
    let t := FixedReference.slot (FixedReference.J I) (Padded.T I.problem)
    Disk.Profile c (G4.pt ∘ localVertex c) (high I.problem p q (fixedHeights N H I) ∘ localVertex c)
      ((h1GuardSign c : Rat) * h1GuardRho c t) := by
  intro t
  have h13 : c < 13 := by omega
  apply Disk.profile_of_vtab c N (Padded.T I.problem) t _ _ h13
    (LoadScale.positive _ _ _) rfl (fun _ _ => rfl)
  intro w hw
  have bound := h1_guard_vertex_lt c w h13 hw
  obtain ⟨read,valid⟩ := FixedReference.record H _ bound
  exact ⟨_,_,read,valid,read_height I p q N H bound⟩

theorem orientation (hc : c < 3) : h1GuardOrientation c = if c = 0 then 1 else -1 := by
  have cs : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases cs with rfl|rfl|rfl <;> decide +kernel

theorem helper_charge (hc : c < 3) (lo : 3 ≤ z) (hi : z < 71) :
    0 ≤ gramCycle (upperGrad G4.pt (high I.problem p q (fixedHeights N H I)) 0)
      (fixedPairs (localVertex c z)) := by
  have a := ((profile I p q N H hc).bound z ⟨lo,hi⟩).1
  rw [signed_helper _ _ hc lo hi]
  change 0 ≤ h1GuardOrientation c * starCurv _ _ _ at a
  rw [orientation hc] at a
  split at a <;> split <;> grind only

theorem helper_index (hc : c < 3) {i : Nat} (hi : i < 68) :
    let x := (G4.guardOf c).vertexStart+i
    10 ≤ x ∧ x < 217 ∧ localVertex c (i+3) = x := by
  intro x
  have cs : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  refine ⟨?_,?_,?_⟩
  · have h : 10 ≤ (G4.guardOf c).vertexStart := by
      rcases cs with rfl|rfl|rfl <;> decide +kernel
    unfold x; omega
  · have h : (G4.guardOf c).vertexStart ≤ 149 := by
      rcases cs with rfl|rfl|rfl <;> decide +kernel
    unfold x; omega
  · change guardVertex (G4.guardOf c) (i+3) = _
    simp only [guardVertex,Nat.add_sub_cancel,x]

variable {D : BinaryTarget.Data} {M : Mesh} {mask : List Bool}
    {X Lay : Nat → Triangle Rat} {V : Nat → Fin 3 → Point Rat}
    {s B : Rat} {l : List Nat}

theorem charges (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (route : RouteValid M mask (traversal M mask))
    (frame : InFrame I.problem D M mask p q (fixedHeights N H I) X Lay V s B)
    (up : Upper reg mask p q (fixedHeights N H I) Lay)
    (hc : c < 3) (b : Boundary c y l) :
    let d := I.problem
    let t := fan reg mask (fixedHeights N H I) V
    let g := sample d D M mask p q t [] c (fixed d y)
    Charges d (FixedReference.J I) c (l.map (fixed d)) g.κ := by
  intro d t g
  constructor
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    rcases b.shape a ha with rfl|rfl|h
    · exact .inl (fixed_small d hc)
    · exact .inr (.inl rfl)
    · simp only [G4.isHelper,Bool.and_eq_true,decide_eq_true_eq] at h
      exact .inr (.inr ⟨a-(G4.guardOf c).vertexStart,by omega,congrArg _ (by omega)⟩)
  · rintro _ _ ⟨i,hi,rfl⟩
    obtain ⟨lo,top,eq⟩ := helper_index hc hi
    have charge := helper_charge I p q N H hc (z:=i+3) (by omega) (by omega)
    rw [eq] at charge
    exact (curvature (c:=c) (y:=y) reg route frame up lo top).symm ▸ charge
  · intro _
    have h : 10 ≤ L43.baseOf c ∧ L43.baseOf c < 217 := by
      have cs : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      rcases cs with rfl|rfl|rfl <;> decide +kernel
    exact (curvature (c:=c) (y:=y) reg route frame up h.1 h.2).trans (baseline I p q N H hc)

end
end Bridge.Chain.Cuts.FanPath
