module

public import ConvexUnfolding.Nets.Canonical.ViewOrders
public import ConvexUnfolding.Nets.PropW.FlatBind

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# W face indices exhaust the actual canonical view records

Assembly A has 1,750 table faces. Assembly B has 49 table faces and the
restored source face with local index two. All lists below refer to the
actual checker traversal under the source-count relabelling.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.MaskAdapter
open ConvexUnfolding.MaskPermutation

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem w_local_faces_a : LocalComb.partR 0 =
    FlatBind.locA 1748 :: FlatBind.locA 1749 :: (List.range 1748).map FlatBind.locA := by
  decide +kernel

private theorem w_local_faces_b : LocalComb.partR 2 = 2 :: (List.range 49).map FlatBind.locB := by
  decide +kernel

theorem canonical_part_nodup (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (part : List Nat) (hp : part∈parts x) : part.Nodup := by
  obtain ⟨p,hm,rfl⟩ := List.mem_map.mp hp
  have hlocal : p.Nodup := by
    change p∈[LocalComb.partR 0,LocalComb.partR 2] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl <;> exact List.nodup_range.filter _
  apply ViewValid.nodup_map_of_inj _ _ hlocal
  intro a b _ _ he
  have hmono := Ext.phiN_mono (srcN x) (LocalComb.srcN_pos x src hx)
  by_cases h : a<b
  · have := hmono a b h
    omega
  by_cases h' : b<a
  · have := hmono b a h'
    omega
  omega

/-- Every traversal record comes from one full face of its canonical part. -/
theorem full_view_record_surjective (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (part : List Nat) (hp : part∈parts x) (i : Nat) (hi : i<(canonicalInput x part).length) :
    ∃ f, f∈part ∧ fullViewRecord x part f=i := by
  let A := canonicalA x part
  let g := canonicalG x
  let r := viewRoute x A g
  let j := (visitAt r i).source
  have hr := (canonical_view_valid x src hx part hp).2
  change RouteValid (bodyView x A g).1 (bodyView x A g).2 r at hr
  have hj : j<A.length := view_index_lt x A g hr i hi
  have hperm := List.mergeSort_perm (part.map (Ext.actIdx (srcN x))) (fun a b => a≤b)
  have hn : A.Nodup := by
    apply hperm.nodup_iff.mpr
    apply ViewValid.nodup_map_of_inj _ _ (canonical_part_nodup x src hx part hp)
    intro a b ha hb he
    exact (BodyView.body_faces Ext.coeffHeight x src hx _ (Labels.mesh_from_data x src hx)).2.1 a b
      ((canonical_part_range x part hp).1 a ha) ((canonical_part_range x part hp).1 b hb) he
  obtain ⟨f,hf,he⟩ := List.mem_map.mp (hperm.mem_iff.mp (show A[j]∈A from List.getElem_mem hj))
  refine ⟨f,hf,?_⟩
  change sourceToOrder r (A.idxOf (Ext.actIdx (srcN x) f))=i
  rw [he,List.Nodup.idxOf_getElem hn j hj]
  exact (hr.2.2.2.2.2.2.1 i (by simpa only [canonicalInput,viewInput,records_length] using hi)).2

def wPartA (x : W) := (LocalComb.partR 0).map (Ext.phiN (srcN x))
def wPartB (x : W) := (LocalComb.partR 2).map (Ext.phiN (srcN x))

theorem w_a_record_covered (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (i : Nat) (hi : i<(canonicalInput x (wPartA x)).length) :
    ∃ j, j<1750 ∧ fullViewRecord x (wPartA x) (Ext.phiN (srcN x) (FlatBind.locA j))=i := by
  have hp : wPartA x∈parts x := List.mem_cons_self ..
  obtain ⟨f,hf,he⟩ := full_view_record_surjective x src hx (wPartA x) hp i hi
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hf
  rw [w_local_faces_a] at hl
  rcases List.mem_cons.mp hl with rfl|hl
  · exact ⟨1748,by decide,he⟩
  rcases List.mem_cons.mp hl with rfl|hl
  · exact ⟨1749,by decide,he⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  exact ⟨j,Nat.lt_trans (List.mem_range.mp hj) (by decide : 1748<1750),he⟩

theorem w_b_record_covered (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (i : Nat) (hi : i<(canonicalInput x (wPartB x)).length) :
    fullViewRecord x (wPartB x) (2*srcN x)=i ∨
      ∃ j, j<49 ∧ fullViewRecord x (wPartB x) (Ext.phiN (srcN x) (FlatBind.locB j))=i := by
  have hp : wPartB x∈parts x := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  obtain ⟨f,hf,he⟩ := full_view_record_surjective x src hx (wPartB x) hp i hi
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hf
  rw [w_local_faces_b] at hl
  rcases List.mem_cons.mp hl with rfl|hl
  · exact Or.inl he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  exact Or.inr ⟨j,List.mem_range.mp hj,he⟩

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_a_record_covered
#print axioms ConvexUnfolding.SectionJ.Canonical.w_b_record_covered
