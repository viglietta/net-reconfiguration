import Bridge.ColumnFaces
import Bridge.Partition
import ConvexUnfolding.Nets.PropW.BodyView
import ConvexUnfolding.Nets.Validation.EdgeCount

namespace Bridge.HullRows
open Column ConvexUnfolding MaskAdapter Regions
open ConvexUnfolding.BinaryTarget (FacetLabel Data EdgeLabel edgeLabels faceLabels containsVertex)
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.PropW.BodyView (edge_incident edges_length facets_strict)
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

abbrev Injective {α β : Type} (v : α → β) : Prop := ∀ {a b}, v a = v b → a = b

def stamp (v : Nat → Nat) (t : Triangle) : FacetLabel :=
  Con.sortLabel (v t.1,v t.2.1,v t.2.2)

def side (v : Nat → Nat) (e : EdgeLabel) : EdgeLabel :=
  (min (v e.1) (v e.2),max (v e.1) (v e.2))

def carries (f : FacetLabel) (e : EdgeLabel) : Prop :=
  e.1 < e.2 ∧ containsVertex f e.1 = true ∧ containsVertex f e.2 = true

theorem stamped {t : Triangle} {u : Nat} (v : Nat → Nat) (h : corner t u) :
    containsVertex (stamp v t) (v u) = true := by
  apply (CanB.containsVertex_sortLabel _ _).mpr
  change v u = v t.1 ∨ v u = v t.2.1 ∨ v u = v t.2.2
  rcases h with rfl|rfl|rfl <;> simp

theorem sorted {v : Nat → Nat} (inj : Injective v) {x y : Nat} (lt : x < y)
    {t : Triangle} (hx : corner t x) (hy : corner t y) :
    carries (stamp v t) (side v (x,y)) := by
  have ne : v x ≠ v y := fun h => Nat.ne_of_lt lt (inj h)
  rcases Nat.lt_or_gt_of_ne ne with pos|neg
  · simp only [carries,side,Nat.min_eq_left (Nat.le_of_lt pos),Nat.max_eq_right (Nat.le_of_lt pos)]
    exact ⟨pos,stamped v hx,stamped v hy⟩
  · simp only [carries,side,Nat.min_eq_right (Nat.le_of_lt neg),Nat.max_eq_left (Nat.le_of_lt neg)]
    exact ⟨neg,stamped v hy,stamped v hx⟩

theorem side_inj {v : Nat → Nat} (inj : Injective v) {a b : EdgeLabel}
    (ha : a.1 < a.2) (hb : b.1 < b.2) (eq : side v a = side v b) : a = b := by
  simp only [side,Prod.mk.injEq] at eq
  have same : (v a.1 = v b.1 ∧ v a.2 = v b.2) ∨
      (v a.1 = v b.2 ∧ v a.2 = v b.1) := by omega
  rcases same with ⟨x,y⟩|⟨x,y⟩
  · exact Prod.ext (inj x) (inj y)
  · have := inj x
    have := inj y
    omega

theorem idx_inj {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {a b : α}
    (ha : a ∈ xs) (hb : b ∈ xs) (eq : xs.idxOf a = xs.idxOf b) : a = b := by
  have left := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  have right := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  simp only [eq] at left
  exact left.symm.trans right

theorem map_inj {α β : Type} {xs : List α} {f : α → β} (ok : (xs.map f).Nodup)
    {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (eq : f a = f b) : a = b := by
  have all := List.pairwise_map.mp ok
  by_cases same : a = b
  · exact same
  · have test : f a ≠ f b := by
      induction xs with
      | nil => contradiction
      | cons x xs ih =>
        obtain ⟨fresh,rest⟩ := List.pairwise_cons.mp all
        rcases List.mem_cons.mp ha with rfl|ta <;> rcases List.mem_cons.mp hb with rfl|tb
        · exact (same rfl).elim
        · exact fresh _ tb
        · exact Ne.symm (fresh _ ta)
        · exact ih ((List.pairwise_map.mpr rest)) ta tb rest
    exact (test eq).elim

theorem map_nodup {α β : Type} {xs : List α} {f : α → β} (ok : xs.Nodup)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp ok
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih rest (fun a ha b hb => inj a (List.mem_cons_of_mem _ ha)
      b (List.mem_cons_of_mem _ hb))⟩
    intro h
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
    exact fresh ((inj _ (List.mem_cons_of_mem _ hy) _ (List.mem_cons_self ..) eq) ▸ hy)

variable {d : Data} {M : Mesh} (mesh : BinaryTarget.meshFromData d = some M)

def number (d : Data) (t : FacetLabel) := (faceLabels d).idxOf t
def index (d : Data) (e : EdgeLabel) := (edgeLabels (faceLabels d)).idxOf e

include mesh in
theorem side_mem {f : FacetLabel} {e : EdgeLabel} (hf : f ∈ faceLabels d) (h : carries f e) :
    e ∈ edgeLabels (faceLabels d) := by
  obtain ⟨a,b⟩ := facets_strict d M mesh f hf
  exact (TriangleEdges.mem_edgeLabels_iff _ _).mpr ⟨f,hf,(CanB.facet_pair_iff _ a b e).mpr h⟩

include mesh in
theorem index_bound {e : EdgeLabel} (he : e ∈ edgeLabels (faceLabels d)) :
    index d e < M.edges.length := by
  rw [edges_length d M mesh]
  exact List.idxOf_lt_length_of_mem he

private theorem touches {f : FacetLabel} {e : EdgeLabel}
    (hf : f ∈ faceLabels d) (h : carries f e) :
    number d f ∈ BinaryTarget.incident (faceLabels d) e := by
  have hi := List.idxOf_lt_length_of_mem hf
  apply (HullEdgeIncidence.mem_incident_iff _ _ _).mpr
  refine ⟨hi,?_⟩
  rw [number,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  exact (List.getElem_idxOf hi).symm ▸ h.2

include mesh in
theorem pair {f g : FacetLabel} {e : EdgeLabel}
    (hf : f ∈ faceLabels d) (hg : g ∈ faceLabels d) (ne : f ≠ g)
    (a : carries f e) (b : carries g e) :
    Hinge.Pair (first M (index d e)) (second M (index d e)) (number d f) (number d g) := by
  have he := side_mem mesh hf a
  have lt := index_bound mesh he
  have read : (edgeLabels (faceLabels d)).getD (index d e) (0,0) = e := by
    have hi := List.idxOf_lt_length_of_mem he
    rw [index,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_idxOf hi
  have ends := edge_incident d M mesh _ lt
  rw [read] at ends
  have f0 := touches hf a
  have f1 := touches hg b
  have diff : number d f ≠ number d g := fun eq => ne (idx_inj hf hg eq)
  simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at f0 f1
  simp only [Hinge.Pair,Regions.first,second,edgeAt,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem lt,Option.getD_some]
  omega

end Bridge.HullRows
