import Bridge.ChainFanSelection

namespace Bridge.Chain.Cuts.FanPath
open ConvexUnfolding MaskAdapter SectionI SectionI.Fib SectionI.Fib.CT
open SectionH.CountingExterior.ExteriorMesh TriangleSemantics
open BinaryTarget (Data FacetLabel faceLabels containsVertex)
open SingleCut Patch ColumnFaces

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
variable {ι : Type} {d : Problem ι} {x y z w c p q L : Nat} {D : Data} {M : Mesh}
    {mask : List Bool} {H : Nat → Rat} {V : Nat → Fin 3 → Point Rat}
    {X Lay : Nat → Triangle Rat} {s B : Rat}

def named (D : Data) (M : Mesh) (mask : List Bool) (x y i : Nat) :=
  ∃ f ∈ faceLabels D, i = sourceToOrder (traversal M mask) (HullRows.number D f) ∧
    containsVertex f x = true ∧ containsVertex f y = true

def known (x y : Nat) :=
  (x < 3 ∧ y = start x) ∨
  (ST.lfX x y < 561 ∧ DF.dirIn (F0 (ST.lfX x y)) x y = true)

instance (x y : Nat) : Decidable (known x y) := by unfold known; infer_instance

theorem fixed_incidence (hc : c < 3) (hx : node c x) (e : y ∈ outerNb x) :
    known x y ∧ known y x := by
  rcases hx with rfl|⟨a,b⟩
  · have check : (fixedOnly x).all (fun v => decide (known x v ∧ known v x)) = true := by
      have cs : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases cs with rfl|rfl|rfl <;> decide +kernel
    rw [outerNb,ite_eq_left hc] at e
    exact of_decide_eq_true (List.all_eq_true.mp check _ e)
  · rw [outerNb,ite_eq_right (by omega : ¬ x < 3)] at e
    obtain ⟨u,v,t,k,_⟩ := (DF.fixed_disk x a b).2.2.2.2 _ e
    rw [known,known,ST.lfX_fixed x y (.inl ⟨a,b⟩),ST.lfX_fixed y x (.inr ⟨a,b⟩)]
    exact ⟨.inr ⟨u,v⟩,.inr ⟨t,k⟩⟩

theorem patch_port (flags : List Bool) (hc : c < 3) :
    ∃ f ∈ faces flags, dart f c (start c) := by
  have cs : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases cs with rfl|rfl|rfl
  · exact ⟨_,last flags,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨(1,2,3),by simp [faces],.inl ⟨rfl,rfl⟩⟩
  · exact ⟨(2,0,3),by simp [faces],.inl ⟨rfl,rfl⟩⟩

theorem of_dir {i : Nat} (a : DF.dirIn (F0 i) x y = true) :
    Column.corner (F0 i) x ∧ Column.corner (F0 i) y := by
  simp only [DF.dirIn,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at a
  unfold Column.corner
  grind only

variable (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (route : RouteValid M mask (traversal M mask))
include reg

theorem named_fixed (k : known x y) :
    named D M mask (fixed d x) (fixed d y)
      (lf d D M mask (fan reg mask H V) (fixed d x) (fixed d y)) := by
  by_cases edge : x < 3 ∧ y = start x
  · obtain ⟨hc,rfl⟩ := edge
    obtain ⟨f,hf,h⟩ := patch_port (Sequence.flags d) hc
    rw [fixed_small d hc,fixed_small d (ends hc).1,lf,lookup_face _ _ _ _ hf _ _ h]
    obtain ⟨a,b⟩ := endpoints h
    exact ⟨_,reg.labelled ((face_iff _ _).mp hf),rfl,HullRows.stamped id a,HullRows.stamped id b⟩
  · obtain ⟨u,v⟩ := k.resolve_left edge
    rw [outside reg edge]
    obtain ⟨a,b⟩ := of_dir v
    exact ⟨_,reg.external _ (Nat.lt_trans u (by decide)),rfl,HullRows.stamped _ a,HullRows.stamped _ b⟩

theorem physical_label {f : FacetLabel} (mem : f ∈ faceLabels D) :
    HullRows.number D f < M.faces.length := by
  rw [(HullEdgeIncidence.meshFromData_decomposition _ _ reg.mesh).2.1]
  simpa only [HullRows.number,List.length_map,faceLabels] using List.idxOf_lt_length_of_mem mem

omit reg in
theorem label_at {f : FacetLabel} (mem : f ∈ faceLabels D) (hit : containsVertex f x = true) :
    ∃ k, GuardOrder.label D (HullRows.number D f) k = x := by
  have lt := List.idxOf_lt_length_of_mem mem
  simp only [GuardOrder.label,HullRows.number,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem lt,List.getElem_idxOf,Option.getD_some]
  rw [containsVertex,decide_eq_true_iff] at hit
  rcases hit with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

include route

theorem named_bound (h : named D M mask x y z) : z < trF M mask := by
  obtain ⟨f,hf,rfl,_⟩ := h
  exact GuardTree.limit route _ (physical_label reg hf)

theorem fixed_bound (hc : c < 3) (hx : node c x) (e : y ∈ outerNb x) :
    let ℓ := lf d D M mask (fan reg mask H V)
    ℓ (fixed d x) (fixed d y) < trF M mask ∧ ℓ (fixed d y) (fixed d x) < trF M mask :=
  ⟨named_bound reg route (named_fixed reg (fixed_incidence hc hx e).1),
    named_bound reg route (named_fixed reg (fixed_incidence hc hx e).2)⟩

end
end Bridge.Chain.Cuts.FanPath
