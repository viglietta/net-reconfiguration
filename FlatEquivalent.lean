import FlatMarks
import FlatCarry
import FlatRules
import HullSurface
import WireSolid

namespace NetSpace.Triangle.Input
open Bloom Spatial Search Atlas ConvexUnfolding TriangleSemantics RationalTriangleTransfer
open MaskAdapter RationalTreeDevelopment ConnectedDevelopment SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI.Strong MeshGlue
set_option maxHeartbeats 700000
noncomputable section
variable {x : Input} {d : Solid x.n} {a : x.Cut}

open ClosedContact

theorem make_model {p : Packet x.n} (layout : Mesh.Layout x.form a p)
    (s : Surface x.form d) (rep : Represents p d) : x.Model d a := by
  refine ⟨s,x.onFace_iff s,x.inside_iff s,?_⟩
  intro f g
  rw [x.layout_adjacent_iff a x.form (fun _ => rfl) (fun _ => rfl) layout,rep.tree]
  simp only [Fin.val_inj]

def Marks (x : Input) (a : x.Cut) (d : Solid x.n) :=
  ∀ i j, i < x.mesh.faces.length → j < x.mesh.faces.length → i ≠ j →
  ContactGlued (x.drawing d i) (x.drawing d j)
    (fun k => meshGlueB x.mesh (Bridge.hinges a) i j k.val)

namespace Model
variable (h : Model x d a)
include h

theorem strict : x.Marks a d ↔ d.Net := by
  constructor
  · intro marks
    apply d.net_iff.mpr
    intro p q eq
    by_cases e : p.face = q.face
    · have p0 : p = q := by
        obtain ⟨f,u,hu⟩ := p
        obtain ⟨g,v,hv⟩ := q
        change f=g at e
        subst g
        have t : u = v := place_inj d allFlat f eq
        subst v
        rfl
      subst q
      exact .stay _
    · have m := marks _ _ (x.face_lt p.face) (x.face_lt q.face) (fun z => e (Fin.ext z))
      rw [drawing_val,drawing_val] at m
      exact h.glued p.mem q.mem eq m
  · intro strong i j hi hj _
    have m := h.marked strong (x.fid i) (x.fid j)
    rw [x.index_eq hi,x.index_eq hj] at m
    exact m

omit h in
theorem no_overlap (st : d.Net) : d.motion.Clear (time.rest (flat x.n)) := by
  rintro p q ⟨ne,inP,inQ⟩ hit
  have g := d.net_iff.mp st _ _ hit
  have e := d.place_glued (time.rest (folded x.n)) p q g
  unfold Motion.Touch at e
  rw [d.initial,d.initial] at e
  have k := inP.2 q.face ne.symm
  rw [e,q.mem.2] at k
  exact lt_irrefl _ k

theorem layout_iff {p : Packet x.n} (layout : Mesh.Layout x.form a p) (r : Bridge.Rule) :
    x.net r a ↔ Flat (mode r) d := by
  have tree := (x.tree_layout a).mpr ⟨p,layout⟩
  rw [x.local_original a tree r (x.drawing d) h.joins h.metrics h.apart]
  change PairwiseDisjoint _ _ ∧ (r = .strict → x.Marks a d) ↔ _
  rw [h.weak,h.strict]
  cases r
  · simp [mode,Flat]
  · simp [mode,Flat]
    exact no_overlap (x:=x) (d:=d)

end Model

theorem realize (x : Input) {a : x.Cut} {p : Packet x.n} (layout : Mesh.Layout x.form a p) :
    ∃ d : Solid x.n, Surface x.form d ∧ Represents p d := by
  obtain ⟨norm⟩ := x.normalized
  obtain ⟨d,f,e,t⟩ := x.assembled norm layout
  exact ⟨d,x.surface d f e,t⟩

theorem net_equivalence (x : Input) (r : Bridge.Rule) (c : x.Cut) :
    x.net r c ↔ NetSpace.Net x.form (mode r) c := by
  constructor
  · intro ok
    obtain ⟨p,layout⟩ := (x.tree_layout c).mp ⟨ok.1,ok.2.1⟩
    obtain ⟨d,s,e⟩ := x.realize layout
    exact ⟨p,layout,d,s,e,((make_model layout s e).layout_iff layout r).mp ok⟩
  · rintro ⟨p,layout,d,s,e,k⟩
    exact ((make_model layout s e).layout_iff layout r).mpr k

end
end NetSpace.Triangle.Input
