import Bridge.GuardMask
import Bridge.GuardScores
import Bridge.Displacement
import Bridge.LocalSigns
import ConvexUnfolding.Nets.Tables.H1LocalWitness
import ConvexUnfolding.Nets.TheoremT.Overlap

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Disk

open ConvexUnfolding MaskAdapter TriangleSemantics MaskPermutation AffineNormalization
open ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ
open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds
open Bridge.Obstruction

noncomputable section

structure Model where
  j : Nat
  p : Nat → Q2
  H : Nat → Rat
  r : Rat
  shape : Profile j p H r

variable {M : Mesh} {b : Block} (D : Model) (c : Copy M b) (h : List Bool)

def Spokes (u : Nat → Nat → Q2) : Prop :=
  ∀ z, IsHelper z → ∀ w ∈ h1Neighbours z, c.kept h z w →
    u (h1LeftFace z w) z = u (h1LeftFace w z) z ∧
    u (h1LeftFace z w) w = u (h1LeftFace w z) w

theorem rows (par : Nat → Nat) (rim : IsRimForest par) (rec : Records c h par)
    (u : Nat → Nat → Q2) (strain : LocalStrain D.p D.H u)
    (glue : Spokes c h u) (Γ : Rat) (gap : Γ ≤ D.r*D.r / power 436) :
    Displacements D.j par D.p u Γ := by
  have hj := D.shape.guard
  have pos (z : Nat) (hz : z < 71) : D.p z = fpPt (FixedGuardData.guardVertex (guardSpec D.j) z) :=
    (D.shape.position z hz).trans (h1_footprint_image D.j z hj hz).symm
  have compat : Glued 1 (shadow c h 1 D.j) D.j u := by
    intro x hx y hy edge
    have e := ((h1_guard_neighbours x hx).2.2.2 y hy).2.2
    exact glue _ hx _ hy ((shadow_iff c h 1 D.j hj e).mp edge)
  obtain ⟨edges,hubs⟩ := D.shape.scores
  exact displacements 1 _ D.j hj par rim (shadow_cut c h 1 D.j hj par rec)
    D.p D.H u pos (footprint_nondegenerate D.j hj D.p pos) strain compat D.r Γ gap
    (fun z hz => (D.shape.bound z hz).2) ⟨edges par,hubs par⟩

def flat (i : Nat) := mapTriangle (h1Signed (h1GuardOrientation D.j)) (h1FaceTriangle D.p i)
def speed (u : Nat → Nat → Q2) (i : Nat) (k : Fin 3) :=
  h1Signed (h1GuardOrientation D.j) (u i (HGT.corner (h1FaceAt i) k.val))

theorem witness (par : Nat → Nat) (rim : IsRimForest par) (hit : Trigger par)
    (Y : Nat → Triangle Rat) (u : Nat → Nat → Q2) (C Γ : Rat) (x : List Bool)
    (approx : CorTF templateFaces.length Y (flat D) (speed D u) (AdmW 4) C Γ)
    (side : C < TheoremT.sideGap x) (delta : Displacements D.j par D.p u Γ) :
    OverlapWitness templateFaces.length Y := by
  have hj := D.shape.guard
  have area := h1_guard_face_area D.p D.j hj D.shape.position
  rcases hit with ⟨t,ht,fire⟩ | ⟨t,ht,fire⟩
  · have helper := h1_edge_tag_helper ht
    have near := (h1_guard_neighbours t.1 helper).2.1 _ (rim.1 t.1 helper)
    rw [fire.1] at near
    exact h1_local_edge_overlap x Y D.p u (h1GuardOrientation D.j) C Γ approx area side
      t.1 t.2.1 helper near (delta.1 t ht fire)
  · obtain ⟨a,b⟩ := delta.2 t ht fire
    exact h1_local_hub_overlap x Y D.p u (h1GuardOrientation D.j) C Γ approx area side
      (h1_hub_spoke_area x D.p D.j hj D.shape.position) a b

structure Expansion (M : Mesh) (h : List Bool) where
  X : Nat → Triangle Rat
  L : Nat → Triangle Rat
  U : Nat → Fin 3 → Point Rat
  C : Rat
  Γ : Rat
  realized : MaskUnfolding M h X
  approx : CorTF M.faces.length X L U (AdmW 4) C Γ

structure View (E : Expansion M h) where
  bounds : ∀ i ∈ b.faces, i < M.faces.length
  ord : Nat → Order
  s : Triangle Rat
  t : Triangle Rat
  nd : Nondegenerate s
  gram : RootGram s t
  u : Nat → Nat → Q2
  strain : LocalStrain D.p D.H u
  glue : Spokes c h u
  side : ∃ x : List Bool, E.C < TheoremT.sideGap x
  gap : E.Γ ≤ D.r*D.r / power 436
  layout : ∀ i, i < templateFaces.length →
    LocalSigns.draw (LocalView.guardIndex c bounds).num ord (h1GuardOrientation D.j)
      (inverseLayout s t E.L) i = flat D i
  vel : ∀ i, i < templateFaces.length →
    LocalSigns.velocity (LocalView.guardIndex c bounds).num ord (h1GuardOrientation D.j)
      (pulledField s t E.U) i = speed D u i

theorem collision (E : Expansion M h) (v : View D c h E) (par : Nat → Nat)
    (rim : IsRimForest par) (rec : Records c h par) (hit : Trigger par) : Collision M E.X := by
  have unit := h1_guard_orientation_unit D.j D.shape.guard
  obtain ⟨approx,back⟩ := LocalSigns.guard c v.bounds v.ord _ unit v.s v.t v.nd v.gram E.approx
  have delta := rows D c h par rim rec v.u v.strain v.glue E.Γ v.gap
  obtain ⟨x,side⟩ := v.side
  exact back (witness D par rim hit _ v.u E.C E.Γ x
    (LocalSigns.rebind approx v.layout v.vel) side delta)

theorem unavoidable (mesh : MeshValid M) (route : RouteValid M h (traversal M h))
    (X : Nat → Triangle Rat) (unf : MaskUnfolding M h X) (over : Collision M X) :
    Overlaps M h := by
  obtain ⟨i,j,hi,hj,ne,p,hp⟩ := over
  have bad := mask_check_false_of_overlap M h X unf ⟨i,j,p,hi,hj,ne,hp⟩
  intro q g d
  apply Classical.byContradiction
  intro clean
  have ok := (check_correct (K := Rat) M h).mpr
    ⟨mesh,route,q,g,d,fun i j hi hj ne p ip => clean ⟨i,j,hi,hj,ne,p,ip⟩⟩
  exact Bool.noConfusion (ok.symm.trans bad)

def Estimates (F : Frame M) : Prop :=
  ∀ b ∈ F.guards, ∃ (c : Copy M b) (D : Model),
    ∀ h, MeshValid M → RouteValid M h (traversal M h) → b.Joined M h →
      ∃ E : Expansion M h, Nonempty (View D c h E)

theorem reject {F : Frame M} (est : Estimates F) : Rejects F := by
  intro b hb
  obtain ⟨c,D,make⟩ := est b hb
  refine ⟨c,?_⟩
  intro h mesh route conn par rim rec hit
  obtain ⟨E,⟨v⟩⟩ := make h mesh route conn
  exact unavoidable h mesh route E.X E.realized (collision D c h E v par rim rec hit)

end
end Bridge.Disk
