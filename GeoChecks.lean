import FlatSurface

namespace NetSpace.Geometry
open Bloom Spatial
noncomputable section

variable {n e : Nat}

def coord (k : Fin 3) (p : V) : ℝ :=
  if k = 0 then p.1 else if k = 1 then p.2.1 else p.2.2

def gap (a : Mesh.Data n e) (f : Fin (n+1)) (p : V) : ℝ :=
  (a.planes f).2 - dot (toV (a.planes f).1) p

def inside (a : Mesh.Data n e) (p : V) := ∀ f, 0 ≤ gap a f p

def keeps (a : Mesh.Data n e) (p q : V) := ∀ f, gap a f p = 0 → gap a f q = 0

abbrev Index (a : Mesh.Data n e) := Fin a.vertices.length

def atV (a : Mesh.Data n e) (i : Index a) := vertexAt a i.val

def shared (a : Mesh.Data n e) (f g : Fin (n+1)) (i : Index a) :=
  gap a f (atV a i) = 0 ∧ gap a g (atV a i) = 0

structure Valid (a : Mesh.Data n e) : Prop where
  volume : ∃ p, ∀ f, 0 < gap a f p
  facets : ∀ f, ∃ p, gap a f p = 0 ∧ ∀ g, g ≠ f → 0 < gap a g p
  distinct : ∀ i j, atV a i = atV a j → i = j
  contained : ∀ i, inside a (atV a i)
  extreme : ∀ i p, inside a p → keeps a (atV a i) p → atV a i = p
  high : ∀ p, inside a p → ∀ k, ∃ i, keeps a p (atV a i) ∧ coord k p ≤ coord k (atV a i)
  low : ∀ p, inside a p → ∀ k, ∃ i, keeps a p (atV a i) ∧ coord k (atV a i) ≤ coord k p
  index : ∀ i, a.u i < a.vertices.length ∧ a.v i < a.vertices.length
  ends : ∀ i, a.u i ≠ a.v i
  pin : ∀ i (j : Index a), a.u i = j.val → toV (a.pin i) = atV a j
  pair : ∀ i, a.left i ≠ a.right i
  corners : ∀ i j, shared a (a.left i) (a.right i) j ↔ j.val = a.u i ∨ j.val = a.v i
  complete : ∀ f g, f ≠ g → ∀ i j, i ≠ j → shared a f g i → shared a f g j →
    ∃! l, a.joins l f g

end
end NetSpace.Geometry
