import Bridge.ChainReading
import Bridge.RegisteredPatch
import ConvexUnfolding.Nets.Fibers.Retain

namespace Bridge.Chain.Registered
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics
open ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.RationalArea (Q3)
open ConvexUnfolding.SectionI SectionI.TheoremT SectionI.Fib.CT SectionI.Fib.RT
open ConvexUnfolding.BinaryTarget (Data FacetLabel faceLabels)
open Bridge.RegisteredPatch (Body)
open Patch ColumnFaces

noncomputable section

def tree (D : Data) (M : Mesh) (mask : List Bool) (ρ : Nat → Nat) (t : Column.Triangle) :=
  sourceToOrder (traversal M mask) (RegisteredPatch.num D ρ t)

def stored (D : Data) (M : Mesh) (mask : List Bool) (i : Nat) :=
  (faceLabels D).getD (visitAt (traversal M mask) i).source (⟨0,0,0⟩ : FacetLabel)

def entry (f : FacetLabel) (k : Fin 3) := ids (f.a,f.b,f.c) k

def raw (D : Data) (M : Mesh) (mask : List Bool) (i : Nat) (k : Fin 3) :=
  entry (stored D M mask i) ((visitAt (traversal M mask) i).order.index k)

def undo (ρ : Nat → Nat) (x : Nat) := by
  classical
  exact if h : ∃ y, ρ y = x then h.choose else 0

def label (D : Data) (M : Mesh) (mask : List Bool) (ρ : Nat → Nat)
    (i : Nat) (k : Fin 3) := undo ρ (raw D M mask i k)

theorem left_inverse {ρ : Nat → Nat} (inj : HullRows.Injective ρ) (x : Nat) :
    undo ρ (ρ x) = x := by
  classical
  have h : ∃ y, ρ y = ρ x := ⟨x,rfl⟩
  rw [undo,dite_eq_left h]
  exact inj h.choose_spec

private theorem contains (f : FacetLabel) (x : Nat) :
    BinaryTarget.containsVertex f x = true ↔ ∃ k, entry f k = x := by
  rw [BinaryTarget.containsVertex,decide_eq_true_iff]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · rintro ⟨k,rfl⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

variable {D : Data} {M : Mesh} {flags : List Bool} {ρ : Nat → Nat} {mask : List Bool}
  (body : Body D M flags ρ) (route : RouteValid M mask (traversal M mask))
include body route

theorem source (f : Column.Triangle) (hf : f ∈ faces flags) :
    tree D M mask ρ f < trF M mask ∧
    (visitAt (traversal M mask) (tree D M mask ρ f)).source = RegisteredPatch.num D ρ f ∧
    stored D M mask (tree D M mask ρ f) = HullRows.stamp ρ f := by
  have h := body.labelled ((face_iff _ _).mp hf)
  have rawBound := List.idxOf_lt_length_of_mem h
  have bound : RegisteredPatch.num D ρ f < M.faces.length := by
    rw [(HullEdgeIncidence.meshFromData_decomposition _ _ body.mesh).2.1]
    simpa only [RegisteredPatch.num,HullRows.number,List.length_map,faceLabels] using rawBound
  obtain ⟨lt,inv⟩ := route.2.2.2.2.2.2.2.1 _ bound
  refine ⟨by rw [trF_eq]; exact lt,inv,?_⟩
  rw [stored,tree,inv,RegisteredPatch.num,HullRows.number,List.getD,
    List.getElem?_eq_getElem rawBound,List.getElem_idxOf]
  rfl

theorem distinct : Distinct flags (tree D M mask ρ) := by
  intro f hf g hg eq
  have a := (source body route f hf).2.1
  have b := (source body route g hg).2.1
  rw [eq] at a
  exact body.num_inj ((face_iff _ _).mp hf) ((face_iff _ _).mp hg) (a.symm.trans b)

theorem represented (f : Column.Triangle) (hf : f ∈ faces flags) (k : Fin 3) :
    ∃ j, label D M mask ρ (tree D M mask ρ f) j = ids f k := by
  have hc : Column.corner f (ids f k) := by
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  obtain ⟨l,e⟩ := (contains _ _).mp (HullRows.stamped ρ hc)
  let o := (visitAt (traversal M mask) (tree D M mask ρ f)).order
  refine ⟨o.inverse.index l,?_⟩
  rw [label,raw,(source body route f hf).2.2,show o.index (o.inverse.index l) = l from
    inverse_index _ _,e,left_inverse body.inj]

theorem names (f : Column.Triangle) (hf : f ∈ faces flags) :
    let lab := label D M mask ρ (tree D M mask ρ f)
    lab 0 ≠ lab 1 ∧ lab 1 ≠ lab 2 ∧ lab 0 ≠ lab 2 := by
  let i := tree D M mask ρ f
  let g := stored D M mask i
  let o := (visitAt (traversal M mask) i).order
  have eq : g = HullRows.stamp ρ f := (source body route f hf).2.2
  have mem : g ∈ faceLabels D := eq.symm ▸ body.labelled ((face_iff _ _).mp hf)
  obtain ⟨a,b⟩ := PropW.BodyView.facets_strict _ _ body.mesh g mem
  have inj (k j : Fin 3) (e : entry g k = entry g j) : k = j := by
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hk with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | rfl | simp [entry,ids] at e; omega
  have in_image (k : Fin 3) : ρ (label D M mask ρ i k) = raw D M mask i k := by
    have inc : BinaryTarget.containsVertex (HullRows.stamp ρ f) (raw D M mask i k) = true :=
      (contains _ _).mpr ⟨o.index k,by rw [← eq]; rfl⟩
    have h := (CanB.containsVertex_sortLabel _ _).mp inc
    change raw D M mask i k = ρ f.1 ∨ raw D M mask i k = ρ f.2.1 ∨ raw D M mask i k = ρ f.2.2 at h
    unfold label
    rcases h with u|u|u <;> rw [u,left_inverse body.inj]
  have distinct (k j : Fin 3) (ne : k ≠ j) : label D M mask ρ i k ≠ label D M mask ρ i j := by
    intro collision
    have e := congrArg ρ collision
    rw [in_image,in_image] at e
    have oe := congrArg o.inverse.index (inj (o.index k) (o.index j) e)
    rw [index_inverse,index_inverse] at oe
    exact ne oe
  exact ⟨distinct _ _ (by decide),distinct _ _ (by decide),distinct _ _ (by decide)⟩

open Holonomy

omit body route in
theorem strain_of_tree (pt : Nat → Q3) (lab : Nat → Fin 3 → Nat)
    (n : Nat) (V : Nat → Fin 3 → Point Rat)
    (strain : FieldStrain n (tri pt lab) (height pt lab) 0 V)
    (i : Nat) (hi : i < n) (hd : lab i 0 ≠ lab i 1 ∧ lab i 1 ≠ lab i 2 ∧ lab i 0 ≠ lab i 2)
    (ids : Nat → Fin 3 → Nat) (h : ∀ k, ∃ j, lab i j = ids i k) :
    Holonomy.strain pt ids (uOf lab V) i := by
  have atCorner (k : Fin 3) : corner (tri pt lab i) k = Holonomy.pos pt (lab i k) := by
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl|rfl|rfl <;> rfl
  intro k l
  obtain ⟨j,hj⟩ := h k
  obtain ⟨t,ht⟩ := h l
  have eq := strain i hi j t
  rw [Rat.zero_mul,Rat.add_zero,atCorner,atCorner] at eq
  rw [height,height,← hj,← ht,uOf_corner _ _ _ hd,uOf_corner _ _ _ hd]
  exact eq

theorem field (pt : Nat → Q3) (V : Nat → Fin 3 → Point Rat)
    (strain : FieldStrain (trF M mask) (tri pt (label D M mask ρ))
      (height pt (label D M mask ρ)) 0 V) :
    Field (label D M mask ρ) flags (tree D M mask ρ) pt (uOf (label D M mask ρ) V) := by
  intro f hf
  apply strain_of_tree _ _ _ _ strain _ (source body route f hf).1 (names body route f hf)
  intro k
  rw [corners_face _ (distinct body route) _ hf]
  exact represented body route f hf k

open ConvexUnfolding.SectionI.Fib.Hol

omit body in
theorem measured {ι : Type} (d : SingleCut.Problem ι) {p q L : Nat}
    (registered : Body D M (Sequence.flags d) ρ)
    (fine : Precision d p q L) (outside : Nat → Q3)
    (external : Nat → List Nat) (fallback : Nat → Nat → Nat)
    (V : Nat → Fin 3 → Point Rat)
    (strain : FieldStrain (trF M mask)
      (tri (positions d outside p q) (label D M mask ρ))
      (height (positions d outside p q) (label D M mask ρ)) 0 V)
    (s : Padded.Point d) (mem : s ∈ Sequence.order d) :
    let v := Sequence.num d s
    let ns := neighbors d p q external v
    let lf := Patch.lookup (Sequence.flags d) (tree D M mask ρ) fallback
    let pt := positions d outside p q
    let u := uOf (label D M mask ρ) V
    ns.Nodup ∧ Cyclic lf v ns ∧ kap (Holonomy.pos pt) u lf v ns = κ d p q s ∧
      Holonomy.pos pt v = Chain.pos d p s := by
  exact read_all (label D M mask ρ) fallback d outside (distinct registered route) fine
    external _ (field registered route _ V strain) s mem

end
end Bridge.Chain.Registered
