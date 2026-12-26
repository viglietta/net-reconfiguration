import FlatNet
import MeshData

namespace NetSpace
open Bloom Spatial Search Mesh SingleCut
open Bloom.Search.Binary (Tuple extract)
noncomputable section
set_option maxHeartbeats 700000
variable {n e : Nat} {a : Data n e}

def toV (t : Tuple) : V := (t 0,t 1,t 2)

def vertexAt (a : Data n e) (i : Nat) : V :=
  Target.real (a.vertices.getD i (0,0,0))

def common (d : Solid n) (f g : Face n) (x : V) :=
  d.onFace f x ∧ d.onFace g x

structure Surface (a : Data n e) (d : Solid n) : Prop where
  solid : d.Input
  forms : ∀ f, ∃ k : ℝ, 0 < k ∧ k • toV (a.planes f).1 = d.plane f ∧
    k * ((a.planes f).2 : ℝ) = d.offset f
  listed : ∀ x, x ∈ a.vertices.map Target.real ↔ d.vertex x
  distinct : (a.vertices.map Target.real).Nodup
  index : ∀ i, a.u i < a.vertices.length ∧ a.v i < a.vertices.length
  ends : ∀ i, vertexAt a (a.u i) ≠ vertexAt a (a.v i)
  pin : ∀ i, toV (a.pin i) = vertexAt a (a.u i)
  pair : ∀ i, a.left i ≠ a.right i
  corners : ∀ i x, d.vertex x →
    (common d (a.left i) (a.right i) x ↔
      x = vertexAt a (a.u i) ∨ x = vertexAt a (a.v i))
  complete : ∀ f g, f ≠ g →
    (∃ x y, x ≠ y ∧ common d f g x ∧ common d f g y) → ∃! i, a.joins i f g

namespace Surface
variable {d : Solid n} (s : Surface a d)
include s

theorem vertex {v : Nat} (h : v < a.vertices.length) : d.vertex (vertexAt a v) := by
  apply (s.listed _).mp
  refine List.mem_map.mpr ⟨a.vertices.getD v (0,0,0),?_,rfl⟩
  simp [List.getD,h]

theorem edge (i : Fin e) {f g} (h : a.joins i f g) :
    common d f g (toV (a.pin i)) ∧
    ∃ y, y ≠ toV (a.pin i) ∧ common d f g y := by
  rw [s.pin]
  have u := (s.corners i _ (s.vertex (s.index i).1)).mpr (.inl rfl)
  have v := (s.corners i _ (s.vertex (s.index i).2)).mpr (.inr rfl)
  refine ⟨?_,vertexAt a (a.v i),(s.ends i).symm,?_⟩
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact u
    · exact And.symm u
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact v
    · exact And.symm v

theorem angle (i : Fin e) {f g} (h : a.joins i f g) :
    0 < 1 + dot (d.plane g) (d.plane f) := by
  obtain ⟨a1,a2⟩ := (s.edge i h).1
  obtain ⟨x,int⟩ := s.solid.volume
  have u := d.unit f
  have v := d.unit g
  have k : Spatial.sq (d.plane g + d.plane f) = 2 * (1 + dot (d.plane g) (d.plane f)) := by
    simp [Spatial.sq,dot] at u v ⊢
    linear_combination u + v
  by_contra! bad
  have z : d.plane g + d.plane f = 0 := by
    have h0 : Spatial.sq (d.plane g + d.plane f) ≤ 0 := by linarith
    generalize (d.plane g + d.plane f) = y at h0 ⊢
    simp only [Spatial.sq,dot] at h0
    ext <;> simp <;> nlinarith [sq_nonneg y.1,sq_nonneg y.2.1,sq_nonneg y.2.2]
  have e1 : d.plane g = -d.plane f := eq_neg_of_add_eq_zero_left z
  have s1 := a1.2
  have s2 := a2.2
  have s3 := int f
  have s4 := int g
  rw [e1] at s2 s4
  simp [dot] at s1 s2 s3 s4
  linarith

theorem realize {c : Masks.Mask e} {p : Packet n} (k : Layout a c p) :
    ∃ D : Solid n, Surface a D ∧ Represents p D := by
  obtain ⟨l,h⟩ := k
  let D : Solid n := {
    plane := d.plane
    offset := d.offset
    pin := fun i => toV (a.pin (l i))
    tree := p.tree
    unit := d.unit
    adjacent := fun i => s.angle _ (h.incidence i)
    child := fun i => (s.edge _ (h.incidence i)).1.2.2
    parent := fun i => (s.edge _ (h.incidence i)).1.1.2 }
  have g : D.Input := by
    refine ⟨s.solid.volume,s.solid.bounded,s.solid.facets,s.solid.vertices,?_⟩
    intro i
    obtain ⟨u,y,z,v⟩ := s.edge _ (h.incidence i)
    exact ⟨y,z,fun x t => by rcases t with rfl|rfl; exact And.symm u; exact And.symm v⟩
  refine ⟨D,⟨g,s.forms,s.listed,s.distinct,s.index,s.ends,s.pin,s.pair,s.corners,s.complete⟩,
    rfl,?_,?_⟩
  · intro i
    change toV ((extract p).joints i).2 = toV (a.pin (l i))
    rw [h.pins]
  · intro f
    change ∃ k : ℝ, 0 < k ∧ k • toV ((extract p).planes f).1 = d.plane f ∧
      k * (((extract p).planes f).2 : ℝ) = d.offset f
    rw [h.planes]
    exact s.forms f
end Surface

def Flat (m : Mode) (d : Solid n) : Prop :=
  match m with
  | .weak => d.motion.Clear (time.rest (flat n))
  | .strict => d.Net

def Net (a : Data n e) (m : Mode) (c : Masks.Mask e) : Prop :=
  ∃ p, Layout a c p ∧ ∃ D : Solid n, Surface a D ∧ Represents p D ∧ Flat m D

theorem flat_ok {p : Packet n} {d : Solid n} (h : Represents p d) (m : Mode) :
    RealSpace.FlatNet.accepts p m = true ↔ Flat m d := by
  cases m
  · exact RealSpace.FlatNet.strict h
  · exact RealSpace.FlatNet.weak h

theorem net_ok {d : Solid n} (s : Surface a d) (m : Mode) (c : Masks.Mask e) :
    Net a m c ↔ ∃ p, Layout a c p ∧ RealSpace.FlatNet.accepts p m = true := by
  constructor
  · rintro ⟨p,l,D,_,u,t⟩
    exact ⟨p,l,(flat_ok u m).mpr t⟩
  · rintro ⟨p,l,w⟩
    obtain ⟨D,f,r⟩ := s.realize l
    exact ⟨p,l,D,f,r,(flat_ok r m).mp w⟩

end
end NetSpace
