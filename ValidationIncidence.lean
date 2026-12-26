import ValidationRead

namespace NetSpace.Validation
open Bloom Spatial Search.Binary Search.Binary.Gen Search.Binary.Turn
open Mesh Geometry
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

def Incidence {n e : Nat} (a : Mesh.Data n e) :=
  (∀ i j, atV a i = atV a j → i = j) ∧
  (∀ i, inside a (atV a i)) ∧
  (∀ i, a.u i < a.vertices.length ∧ a.v i < a.vertices.length) ∧
  (∀ i, a.u i ≠ a.v i) ∧
  (∀ i (j : Index a), a.u i = j.val → toV (a.pin i) = atV a j) ∧
  (∀ i, a.left i ≠ a.right i) ∧
  (∀ i j, shared a (a.left i) (a.right i) j ↔ j.val = a.u i ∨ j.val = a.v i) ∧
  (∀ f g, f ≠ g → ∀ i j, i ≠ j → shared a f g i → shared a f g j → ∃! l, a.joins l f g)

namespace Table
variable {X : Type} {w : X → Word} {n e : X → Nat} {a : ∀ x, Mesh.Data (n x) (e x)}
    (h : Table w a)
include h

private theorem uniqueVertices : Can w (fun x => ∀ i j, atV (a x) i = atV (a x) j → i = j) := by
  let m := fun x => (a x).vertices.length
  let g := h.liftBy m
  let k := g.liftBy (fun y => m y.1)
  refine allFin h.vertices (allFin g.vertices ?_)
  exact ((k.corner ((idx w m).lift _)).eq (k.corner (idx _ _))).imp
    (cfin ((idx w m).lift _) (idx _ _))

private theorem verticesIn : Can w (fun x => ∀ i, inside (a x) (atV (a x) i)) := by
  let g := h.liftBy (fun x => (a x).vertices.length)
  refine allFin h.vertices ?_
  exact g.inPoly (g.corner (idx _ _))

private theorem indices : Can w (fun x => ∀ i,
    (a x).u i < (a x).vertices.length ∧ (a x).v i < (a x).vertices.length) := by
  let g := h.liftBy e
  refine allFin h.edges ?_
  exact (clt (u_time g Sigma.snd (idx w e)) g.vertices).and
    (clt (v_time g Sigma.snd (idx w e)) g.vertices)

private theorem differentEnds : Can w (fun x => ∀ i, (a x).u i ≠ (a x).v i) := by
  let g := h.liftBy e
  refine allFin h.edges ?_
  exact (cnat (u_time g Sigma.snd (idx w e)) (v_time g Sigma.snd (idx w e))).not

private theorem correctPin : Can w (fun x => ∀ i (j : Index (a x)), (a x).u i = j.val →
    toV ((a x).pin i) = atV (a x) j) := by
  let g := h.liftBy e
  let t := fun y : Mark e => (a y.1).vertices.length
  let k := g.liftBy t
  have v : Vec (more w e) (fun y => toV ((a y.1).pin y.2)) := Vec.point (g.pin (idx w e))
  refine allFin h.edges (allFin g.vertices ?_)
  exact (cnat ((u_time g Sigma.snd (idx w e)).lift t) (idx _ t)).imp
    ((v.lift t).eq (k.corner (idx _ t)))

private theorem differentFaces : Can w (fun x => ∀ i, (a x).left i ≠ (a x).right i) := by
  let g := h.liftBy e
  refine allFin h.edges ?_
  exact (cfin (left_time g Sigma.snd (idx w e)) (right_time g Sigma.snd (idx w e))).not

private theorem marked {f g : ∀ x, Fin (n x + 1)} {i : ∀ x, Index (a x)}
    (r : Idx w f) (s : Idx w g) (u : Idx w i) :
    Can w (fun x => shared (a x) (f x) (g x) (i x)) :=
  ((h.valGap (h.corner u) r).eq Scalar.zero).and ((h.valGap (h.corner u) s).eq Scalar.zero)

private theorem correctEnds : Can w (fun x => ∀ i j,
    shared (a x) ((a x).left i) ((a x).right i) j ↔ j.val = (a x).u i ∨ j.val = (a x).v i) := by
  let g := h.liftBy e
  let t := fun y : Mark e => (a y.1).vertices.length
  let k := g.liftBy t
  refine allFin h.edges (allFin g.vertices ?_)
  exact ciff (k.marked ((left_time g Sigma.snd (idx w e)).lift t)
    ((right_time g Sigma.snd (idx w e)).lift t) (idx _ t))
    ((cnat (idx _ t) ((u_time g Sigma.snd (idx w e)).lift t)).or
      (cnat (idx _ t) ((v_time g Sigma.snd (idx w e)).lift t)))

private theorem joinsAt {f g : ∀ x, Fin (n x + 1)} {i : ∀ x, Fin (e x)}
    (r : Idx w f) (s : Idx w g) (u : Idx w i) :
    Can w (fun x => (a x).joins (i x) (f x) (g x)) := by
  have l := left_time h i u
  have t := right_time h i u
  exact ((cfin l r).and (cfin t s)).or ((cfin l s).and (cfin t r))

private theorem uniqueEdge {f g : ∀ x, Fin (n x + 1)} (r : Idx w f) (s : Idx w g) :
    Can w (fun x => ∃! l, (a x).joins l (f x) (g x)) := by
  let t := h.liftBy e
  let e' := fun y : Mark e => e y.1
  let t' := t.liftBy e'
  unfold ExistsUnique
  refine anyFin h.edges ?_
  refine (t.joinsAt (r.lift e) (s.lift e) (idx w e)).and ?_
  refine allFin t.edges ?_
  exact (t'.joinsAt ((r.lift e).lift e') ((s.lift e).lift e') (idx _ e')).imp
    (cfin (idx _ e') ((idx w e).lift e'))

private theorem edgePair {f g : ∀ x, Fin (n x + 1)} (r : Idx w f) (s : Idx w g) :
    Can w (fun x => ∀ i j, i ≠ j → shared (a x) (f x) (g x) i →
      shared (a x) (f x) (g x) j → ∃! l, (a x).joins l (f x) (g x)) := by
  let m := fun x => (a x).vertices.length
  let m' := fun y : Mark m => m y.1
  let t := h.liftBy m
  let k := t.liftBy m'
  have r' : Idx (more (more w m) m') (fun y => f y.1.1) := (r.lift m).lift m'
  have s' : Idx (more (more w m) m') (fun y => g y.1.1) := (s.lift m).lift m'
  refine allFin h.vertices (allFin t.vertices ?_)
  exact (cfin ((idx w m).lift m') (idx _ m')).not.imp
    ((k.marked r' s' ((idx w m).lift m')).imp
      ((k.marked r' s' (idx _ m')).imp (k.uniqueEdge r' s')))

private theorem completeEdges : Can w (fun x => ∀ f g, f ≠ g → ∀ i j, i ≠ j →
    shared (a x) f g i → shared (a x) f g j → ∃! l, (a x).joins l f g) := by
  let m := fun x => n x + 1
  let m' := fun y : Mark m => m y.1
  let t := h.liftBy m
  let k := t.liftBy m'
  refine allFin h.faces (allFin t.faces ?_)
  exact (cfin ((idx w m).lift m') (idx _ m')).not.imp
    (k.edgePair ((idx w m).lift m') (idx _ m'))

theorem incidence : Can w (fun x => Incidence (a x)) :=
  h.uniqueVertices.and (h.verticesIn.and (h.indices.and (h.differentEnds.and
    (h.correctPin.and (h.differentFaces.and (h.correctEnds.and h.completeEdges))))))

end Table
end
end NetSpace.Validation
