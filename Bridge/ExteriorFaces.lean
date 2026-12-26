import Bridge.ExteriorRoute
import ConvexUnfolding.Nets.PropW.BodyView

namespace Bridge.ExteriorRoute
open ConvexUnfolding MaskAdapter ExteriorFrame Regions
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.PropW.BodyView (edge_of_label edge_incident)
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000

variable {M : Mesh} {flags : List Bool} (p : Join M flags)

theorem incident {bits : Complexity.Word} (parsed : BinaryTarget.parseMesh bits = some M)
    (y : Nat) (hy : y < M.faces.length) :
    ∃ e, e < M.edges.length ∧ (y = first M e ∨ y = second M e) := by
  unfold BinaryTarget.parseMesh at parsed
  obtain ⟨d,_,mesh⟩ := Option.bind_eq_some_iff.mp parsed
  have faces := (HullEdgeIncidence.meshFromData_decomposition d M mesh).2.1
  have size : y < (BinaryTarget.faceLabels d).length := by
    simpa only [faces,BinaryTarget.faceLabels,List.length_map] using hy
  let f := (BinaryTarget.faceLabels d)[y]
  have label : (f.a,f.b) ∈ BinaryTarget.edgeLabels (BinaryTarget.faceLabels d) :=
    (TriangleEdges.mem_edgeLabels_iff _ _).mpr ⟨f,List.getElem_mem _,.inl rfl⟩
  obtain ⟨e,bound,eq⟩ := edge_of_label d M mesh _ label
  have endpoints := edge_incident d M mesh e bound
  rw [eq] at endpoints
  have mem : y ∈ BinaryTarget.incident (BinaryTarget.faceLabels d) (f.a,f.b) := by
    refine (HullEdgeIncidence.mem_incident_iff _ _ _).mpr ⟨size,?_⟩
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem size,BinaryTarget.containsVertex,f]
  rw [endpoints] at mem
  refine ⟨e,bound,?_⟩
  simpa [first,second,edgeAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound] using mem

private def listed (y : Nat) := y ∈ p.patch.faces ∨ ∃ i, i < 1797 ∧ y = p.face i

private theorem pair {e a b : Nat}
    (eq : Hinge.Pair (first M e) (second M e) a b) (left : listed p a) (right : listed p b) :
    listed p (first M e) ∧ listed p (second M e) := by
  rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨left,right⟩
  · exact ⟨right,left⟩

private theorem side (ports : Ports p) (i : Nat) (hi : i < 2697) :
    listed p (first M (p.edge i)) ∧ listed p (second M (p.edge i)) := by
  by_cases special : ∃ c, c < 3 ∧ i = port 1 c
  · obtain ⟨c,hc,rfl⟩ := special
    obtain ⟨x,hx,eq⟩ := ports c hc
    rw [port_eq 1 c hc] at hi ⊢
    exact pair p eq (.inl hx) (.inr ⟨_,(inc_spec _ hi).1,rfl⟩)
  · have np := nonport_of_ne 1 i hi (fun c hc eq => special ⟨c,hc,eq⟩)
    obtain ⟨lo,_,info⟩ := inc_spec i hi
    have high : (I0 i).2 < 1797 := by
      rcases info with ⟨_,eq⟩|⟨_,_,high,_⟩
      · exact eq.symm ▸ lo
      · exact high
    exact pair p (link p i hi np) (.inr ⟨_,lo,rfl⟩) (.inr ⟨_,high,rfl⟩)

theorem attach {bits : Complexity.Word} (parsed : BinaryTarget.parseMesh bits = some M)
    (ports : Ports p) : Attach p := by
  refine ⟨ports,?_⟩
  intro y hy
  obtain ⟨e,he,chosen⟩ := incident parsed y hy
  have both : listed p (first M e) ∧ listed p (second M e) := by
    rcases List.mem_append.mp (p.partition.symm.subset (List.mem_range.mpr he)) with patch|ext
    · obtain ⟨a,b⟩ := p.index.inside e patch
      exact ⟨.inl a,.inl b⟩
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ext
      exact side p ports i (List.mem_range.mp hi)
  rcases chosen with rfl|rfl
  · exact both.1
  · exact both.2

private theorem exact_of_cover {xs ys : List Nat} (nd : xs.Nodup) (cover : xs ⊆ ys)
    (size : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => rw [List.eq_nil_of_length_eq_zero size.symm]
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have mem := cover (List.mem_cons_self ..)
    refine List.cons_perm_iff_perm_erase.mpr ⟨mem,ih rest ?_ ?_⟩
    · intro y hy
      have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (cover (List.mem_cons_of_mem x hy))
    · rw [List.length_erase]
      simp [mem,← size]

theorem faces_perm (a : Attach p) :
    (p.patch.faces ++ (List.range 1797).map p.face).Perm (List.range M.faces.length) := by
  apply List.Perm.symm
  apply exact_of_cover List.nodup_range
  · intro y hy
    apply List.mem_append.mpr
    rcases a.cover y (List.mem_range.mp hy) with mem|⟨i,hi,rfl⟩
    · exact .inl mem
    · exact .inr (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  · simp only [List.length_append,List.length_map,List.length_range,p.boundary]

theorem face_bound (a : Attach p) (i : Nat) (hi : i < 1797) : p.face i < M.faces.length :=
  List.mem_range.mp ((faces_perm p a).subset
    (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))))

theorem patch_bound (a : Attach p) {i : Nat} (hi : i ∈ p.patch.faces) : i < M.faces.length :=
  List.mem_range.mp ((faces_perm p a).subset (List.mem_append.mpr (.inl hi)))

theorem separate (a : Attach p) (i : Nat) (hi : i < 1797) : p.face i ∉ p.patch.faces := by
  have disjoint := (List.nodup_append.mp ((faces_perm p a).symm.nodup List.nodup_range)).2.2
  exact fun h => disjoint _ h _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩) rfl

theorem face_inj (a : Attach p) {i j : Nat} (hi : i < 1797) (hj : j < 1797)
    (eq : p.face i = p.face j) : i = j := by
  have nd := (List.nodup_append.mp ((faces_perm p a).symm.nodup List.nodup_range)).2.1
  have inv (k : Nat) (hk : k < 1797) : ((List.range 1797).map p.face).idxOf (p.face k) = k := by
    have result := List.Nodup.idxOf_getElem nd k (by simpa using hk)
    rw [List.getElem_map,List.getElem_range] at result
    exact result
  exact (inv i hi).symm.trans ((congrArg (fun y => ((List.range 1797).map p.face).idxOf y)
    eq).trans (inv j hj))

end Bridge.ExteriorRoute
