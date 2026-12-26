import Bridge.PivotDegree
import Bridge.EmitAligned

namespace Bridge.Pivot
open SingleCut Spokes Plan RowSchedule
open ConvexUnfolding BinaryTarget MaskAdapter RegisteredPatch HullRows
noncomputable section
open Classical
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

def actual {m : Nat} (raw : Data) (v : Nat) (e : Fin m) : Prop :=
  let k := (edgeLabels (faceLabels raw)).getD e.val (0,0)
  k.1 = v ∨ k.2 = v

def small (m : Nat) (raw : Data) (v : Nat) : Prop :=
  ∀ es : List (Fin m), es.Nodup → (∀ e ∈ es, actual raw v e) → es.length ≤ 5

def allowed {m : Nat} (raw : Data) (v : Nat) (e : Fin m) : Prop :=
  small m raw v ∧ actual raw v e

variable {n : Nat} (I : Instance n)
  {raw : Data} {M : Mesh} (p : RegisteredPatch.Body raw M (Sequence.flags I.problem) id)

abbrev framed := ExteriorFrame.frame p.join
abbrev ext := ExteriorRoute.outside p.join
abbrev tbl := Installed.table I (Assembled.generated I p.join (ext I p))
abbrev SiteI := Site (Sum (Fin n) Bool) (Slots.Item I.problem.cnf)

theorem official (e : Fin M.edges.length) (h : ((tbl I p).row e).inside) :
    (tbl I p).row e ∈ rows I.problem := by
  by_cases he : e.val ∈ (framed I p).patch.edges
  · exact (RowsFromFrame.internal I.problem (framed I p) (ext I p) rfl he).1
  · change (RowsFromFrame.classify I.problem (framed I p) (ext I p) e).inside at h
    rw [RowsFromFrame.exterior _ _ _ he] at h
    contradiction

private theorem above (z : SiteI I) : 3 < Sequence.num I.problem (Leaf.point z) := by
  have a : Leaf.point (s := Padded.s I.problem) z ≠ .left ∧
      Leaf.point (s := Padded.s I.problem) z ≠ .right ∧
      Leaf.point (s := Padded.s I.problem) z ≠ .first := by
    cases z with
    | ordinary => simp [Leaf.point]
    | pair _ t => cases t <;> simp [Leaf.point]
  have l := mt (Sequence.inject I.problem) a.1
  have r := mt (Sequence.inject I.problem) a.2.1
  have f := mt (Sequence.inject I.problem) a.2.2
  rw [Sequence.left] at l
  rw [Sequence.right] at r
  rw [Sequence.first] at f
  have := Sequence.skip I.problem (Leaf.point z)
  omega

private theorem at_label {m : Nat} (d : Data) (v : Nat) (e : Fin m) {k : EdgeLabel}
    (hm : k ∈ edgeLabels (faceLabels d)) (he : index d k = e.val) :
    actual d v e ↔ k.1 = v ∨ k.2 = v := by
  simp only [actual,← he,index,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm),
    List.getElem_idxOf,Option.getD_some]

private theorem inside_at (z : SiteI I) (e : Fin M.edges.length)
    (he : e.val ∈ (framed I p).patch.edges) :
    actual raw (Sequence.num I.problem (Leaf.point z)) e ↔
      ((tbl I p).row e).ends.1 = Leaf.point z ∨ ((tbl I p).row e).ends.2 = Leaf.point z := by
  obtain ⟨k,hk,h⟩ := List.mem_map.mp (show e.val ∈ (InsertedEdges.edges
    (Sequence.flags I.problem)).map (addr raw id) from he)
  rw [at_label raw _ _ (p.marked hk).2 h]
  have eq : key I.problem ((tbl I p).row e) = k := by
    have a := (RowsFromFrame.internal I.problem (framed I p) (ext I p) rfl he).2
    change key I.problem ((tbl I p).row e) = FlagEdges.sorted
      (RegisteredPatch.endpoints raw _ id e.val).1 (RegisteredPatch.endpoints raw _ id e.val).2 at a
    refine a.trans ?_
    rw [← h,p.lookup hk]
    exact FlagEdges.sorted_eq (p.marked hk).1
  have sort : side id k = k := FlagEdges.sorted_eq (p.marked hk).1
  rw [sort,← eq]
  by_cases ins : ((tbl I p).row e).inside
  · rw [key_inside _ ins]
    have inj (x y : Padded.Point I.problem) :
        Sequence.num I.problem x = Sequence.num I.problem y ↔ x = y :=
      ⟨Sequence.inject _,congrArg _⟩
    rw [← inj,← inj]
    simp only [FlagEdges.sorted]
    omega
  · rw [key_outside _ ins]
    have lo := above I z
    generalize (tbl I p).row e = r at ins ⊢
    cases r <;> try exact False.elim (ins trivial)
    cases z with
    | pair _ t => cases t <;> simp [Row.ends,Leaf.point] at lo ⊢ <;> omega
    | ordinary => simp [Row.ends,Leaf.point] at lo ⊢; omega

theorem physical : Leaf.Numbered (tbl I p) (Sequence.num I.problem) (actual raw) := by
  intro z e
  by_cases h : e.val ∈ (framed I p).patch.edges
  · exact inside_at I p z e h
  have out : (tbl I p).row e = .outside (ext I p e) :=
    RowsFromFrame.exterior _ _ _ h
  have mem := p.partition.symm.subset (List.mem_range.mpr e.isLt)
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp ((List.mem_append.mp mem).resolve_left h)
  rw [at_label raw _ _ (p.ext_mem (List.mem_range.mp hi)) eq,out]
  let v := Sequence.num I.problem (Leaf.point z)
  have low := above I z
  have high := Sequence.bound I.problem (Leaf.point z)
  have neq (i : Nat) : fixed (Sequence.flags I.problem) id i ≠ v := by
    simp only [fixed,id_eq,ColumnFaces.number,Sequence.flags_count,v]
    split <;> omega
  have away : Leaf.point (s:=Padded.s I.problem) z ≠ .left := by
    intro hh
    rw [hh,Sequence.left] at low
    omega
  simp only [Row.ends,Ne.symm away,or_self,iff_false,side]
  generalize ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh.E0 i = a
  have h1 := neq a.1
  have h2 := neq a.2
  unfold v at h1 h2
  omega

theorem numbered : Leaf.Numbered (tbl I p) (Sequence.num I.problem) (allowed raw) := by
  intro z e
  have att := physical I p z
  suffices small M.edges.length raw (Sequence.num I.problem (Leaf.point z)) by
    exact (and_iff_right this).trans (att e)
  intro es nd he
  let f := (tbl I p).row
  have ins (i) (hi : i ∈ es) : (f i).inside := by
    have h := (att i).mp (he _ hi)
    change (f i).ends.1 = _ ∨ (f i).ends.2 = _ at h
    generalize f i = r at h ⊢
    cases r <;> try trivial
    cases z with
    | pair _ t => cases t <;> simp [Row.ends,Leaf.point] at h
    | ordinary => simp [Row.ends,Leaf.point] at h
  have unique : (es.map f).Nodup := map_nodup nd fun i hi j _ eq =>
    RowsFromFrame.unique I.problem (framed I p) (ext I p) rfl (ins i hi) eq
  have sub : es.map f ⊆ (rows I.problem).filter (touches (Leaf.point z)) := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    exact List.mem_filter.mpr ⟨official I p i (ins i hi),decide_eq_true ((att i).mp (he _ hi))⟩
  have bound := unique.length_le_of_subset sub
  rw [List.length_map,← List.countP_eq_length_filter] at bound
  exact Nat.le_trans bound (rows_degree _ _)

end
end Bridge.Pivot
