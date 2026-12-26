import Bridge.ChainPlaced

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment CanonicalTreeUnfolding ConnectedDevelopment
open SectionI SectionI.TheoremT SectionI.Fib SectionI.Fib.CP
open SectionJ.TheoremT.SourcePhase SectionK.RootCutGeometry
open SectionH.CountingExterior.ExteriorMesh
open GuardOrder (label)
open SingleCut

noncomputable section
set_option maxHeartbeats 700000
variable {ι : Type} {d : Problem ι} {D : BinaryTarget.Data} {M : Mesh}
    {p q i j x y z : Nat} {mask : List Bool} {H : Nat → Rat}
    {X Lay : Nat → Triangle Rat} {V : Nat → Fin 3 → Point Rat} {s B : Rat}

theorem upper_positive (hi : i < 561) : 0 < tableArea i := by
  have ok := Ext.faceOK_at i (by omega)
  change Ext.faceOK i (F0 i) = true at ok
  unfold Ext.faceOK at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,hi,ite_true] at ok
  obtain ⟨⟨⟨a,b⟩,c⟩,h⟩ := ok
  exact Ext.fpPt_det_pos _ _ _ a b c h

theorem perm_remaining (k l r : Fin 3) (h : Perm3 (k,l,r)) : remaining k l = r := by
  rcases fin3_cases k with rfl|rfl|rfl <;> rcases fin3_cases l with rfl|rfl|rfl <;>
    rcases fin3_cases r with rfl|rfl|rfl <;> first | rfl | simp [Perm3] at h

theorem order_ne (o : Order) {a b : Fin 3} (h : a ≠ b) : o.index a ≠ o.index b := by
  intro e
  have w := congrArg o.inverse.index e
  rw [index_inverse,index_inverse] at w
  exact h w

variable (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (route : RouteValid M mask (traversal M mask))
    (frame : InFrame d D M mask p q H X Lay V s B)
include reg

theorem upper_directed (p q : Nat) (H : Nat → Rat) (hi : i < 561)
    (e : DF.dirIn (F0 i) x y = true) :
    Directed D (points d p q H) (reg.join.face i) (fixed d x) (fixed d y) := by
  obtain ⟨k,l,r,perm,hk,hl,ha⟩ := cut_order e
  obtain ⟨o,read⟩ := GuardOrder.external reg i (by omega)
  have names (a : Fin 3) : label D (reg.join.face i) (o.index a) =
      fixed d (SectionJ.Labels.labelAt (F0 i) a) := read a
  have kl : k ≠ l := perm.1
  refine ⟨o.index k,o.index l,order_ne _ kl,(names k).trans (congrArg _ hk),
    (names l).trans (congrArg _ hl),?_⟩
  rw [← index_remaining o k l kl,perm_remaining _ _ _ perm,names,
    fixed_xy,fixed_xy,fixed_xy,← hk,← hl,ha]
  exact upper_positive hi

theorem edge_adj (hz : z < 2697) (bit : mask.getD (reg.join.edge z) false = true)
    (hit : Hinge.Pair (Regions.first M (reg.join.edge z)) (Regions.second M (reg.join.edge z)) i j) :
    Adjacent M mask i j :=
  ⟨_,ExteriorRoute.bound reg.join z hz,bit,hit.imp id And.symm⟩

include route frame

theorem upper_step (hz : z < 2697) (np : isPortB (E0 z) = false)
    (a : (I0 z).1 < 561) (b : (I0 z).2 < 561) (bit : mask.getD (reg.join.edge z) false = true) :
    Placed D M mask (points d p q H) Lay (reg.join.face (I0 z).1) ↔
    Placed D M mask (points d p q H) Lay (reg.join.face (I0 z).2) := by
  have pair := ExteriorRoute.link reg.join z hz np
  have ij := edge_adj reg hz bit pair
  have ji := edge_adj reg hz bit pair.symm
  have hi := ExteriorRoute.face_bound reg.join reg.attachment (I0 z).1 (by omega)
  have hj := ExteriorRoute.face_bound reg.join reg.attachment (I0 z).2 (by omega)
  rcases (fixed_incidence_orientation z hz np).1 with ⟨f,g⟩ | ⟨f,g⟩
  all_goals
    have left := upper_directed reg p q H a f
    have right := upper_directed reg p q H b g
    exact ⟨step_placed reg route frame ij hj left right,step_placed reg route frame ji hi right left⟩

end
end Bridge.Chain.Cuts
