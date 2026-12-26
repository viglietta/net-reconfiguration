import Bridge.ChainFanSelection
import Bridge.CrossingPivot
import ConvexUnfolding.Nets.Tables.BeforeD2RootReach

namespace Bridge.Chain.Cuts.FanPath
open ConvexUnfolding MaskAdapter SectionI SectionI.Fib
open SectionH.CountingExterior.ExteriorMesh
open SingleCut Bridge.Crossings
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 15000
open BinaryTarget (edgeLabels faceLabels)
open Classical SectionI.H1Cert
variable {ι : Type} {d : Problem ι} {D : BinaryTarget.Data} {M : Mesh}
    {mask : List Bool} (reg : RegisteredPatch.Body D M (Sequence.flags d) id)

def owns (mask : List Bool) (B : Color) (x : Nat) : Prop :=
  ∃ c, c < 3 ∧ Reach (forest reg mask) x c ∧ B c = true

def extend (mask : List Bool) (B : Color) : Color := fun x =>
  if x < 3 + Padded.count d then decide (owns reg mask B x) else B (unfix d x)

theorem fixed_color (locked : (frameOf reg).Locked mask) (B : Color) (x : Nat) :
    extend reg mask B (fixed d x) = B x := by
  rw [extend]
  by_cases h : x < 3
  · rw [fixed_small d h,ite_eq_left (by omega : x < 3 + Padded.count d)]
    have iff : owns reg mask B x ↔ B x = true := by
      constructor
      · rintro ⟨c,hc,path,value⟩
        rw [(Column.rooted _ (reg.full.sym mask) locked.conn locked.forest).separated
          x c h hc path]
        exact value
      · intro hx
        exact ⟨x,h,.refl _,hx⟩
    simp only [iff]
    cases B x <;> rfl
  · have ge : ¬ fixed d x < 3 + Padded.count d := by
      rw [fixed_value,ite_eq_right h]; omega
    rw [ite_eq_right ge,unfix_fixed]

theorem color_internal (B : Color) (i : Nat)
    (hi : i ∈ (RegisteredPatch.patch D (Sequence.flags d) id).edges)
    (off : mask.getD i false = false) :
    extend reg mask B (reg.full.left i) = extend reg mask B (reg.full.right i) := by
  obtain ⟨f,g,hf,hg,ne,_,_,diff,fx,fy,gx,gy⟩ := reg.full.row _ hi
  have adj : forest reg mask (reg.full.left i) (reg.full.right i) := by
    refine ⟨⟨diff,f,g,hf,hg,ne,fx,fy,gx,gy⟩,?_⟩
    rintro ⟨j,hj,keep,same⟩
    have e := reg.full.unique j hj i hi same
    rw [e,off] at keep
    contradiction
  have back : forest reg mask (reg.full.right i) (reg.full.left i) :=
    ⟨Dual.ie_symm adj.1,fun h => adj.2 (reg.full.sym _ _ _ h)⟩
  have iff : owns reg mask B (reg.full.left i) ↔ owns reg mask B (reg.full.right i) := by
    constructor
    · rintro ⟨c,h,p,v⟩; exact ⟨c,h,.step back p,v⟩
    · rintro ⟨c,h,p,v⟩; exact ⟨c,h,.step adj p,v⟩
  have x := (Patch.coherent _).below _ hf _ fx
  have y := (Patch.coherent _).below _ hf _ fy
  rw [Column.size] at x y
  have sz := Sequence.flags_count d
  rw [extend,extend,ite_eq_left (by omega : reg.full.left i < 3+Padded.count d),
    ite_eq_left (by omega : reg.full.right i < 3+Padded.count d)]
  exact congrArg (fun P : Prop => decide P) (propext iff)

private theorem sorted (B : Color) (x y : Nat) :
    B (min x y) = B (max x y) ↔ B x = B y := by
  rcases Nat.le_total x y with h|h
  · rw [Nat.min_eq_left h,Nat.max_eq_right h]
  · rw [Nat.min_eq_right h,Nat.max_eq_left h]; exact eq_comm

theorem exterior_color (route : RouteValid M mask (traversal M mask))
    (locked : (frameOf reg).Locked mask) (B : Color)
    (off : ∀ i, i < 2697 → mask.getD (reg.join.edge i) false = false →
      B (E0 i).1 = B (E0 i).2) :
    ∀ i, i < 2697 → B (E0 i).1 = B (E0 i).2 := by
  let C := extend reg mask B
  have e (i : Nat) : C (HullRows.side (fixed d) (E0 i)).1 =
      C (HullRows.side (fixed d) (E0 i)).2 ↔ B (E0 i).1 = B (E0 i).2 := by
    simp only [HullRows.side,sorted,C,fixed_color reg locked]
  have agree := SectionJ.Registered.cut_colors_equal D M reg.mesh mask
    (traversal M mask) route C (by
      intro i hi h
      have cover := reg.partition.mem_iff.mpr (List.mem_range.mpr hi)
      rcases List.mem_append.mp cover with patch|outer
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp patch
        have mem := (reg.marked hu).2
        have a := color_internal reg B _ (List.mem_map_of_mem hu) h
        change C (RegisteredPatch.endpoints D (Sequence.flags d) id (RegisteredPatch.addr D id u)).1 =
          C (RegisteredPatch.endpoints D (Sequence.flags d) id (RegisteredPatch.addr D id u)).2 at a
        rw [reg.lookup hu] at a
        rw [RegisteredPatch.addr,HullRows.index,List.getD,List.getElem?_eq_getElem
          (List.idxOf_lt_length_of_mem mem),List.getElem_idxOf]
        exact (sorted C _ _).mpr a
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp outer
        have mem := reg.ext_mem (List.mem_range.mp hj)
        rw [RegisteredPatch.extEdge,RegisteredPatch.addr,HullRows.index,List.getD,List.getElem?_eq_getElem
          (List.idxOf_lt_length_of_mem mem),List.getElem_idxOf]
        exact (e j).mpr (off j (List.mem_range.mp hj) h))
  exact fun i hi => (e i).mp (agree _ (reg.ext_mem hi))
end
end Bridge.Chain.Cuts.FanPath
