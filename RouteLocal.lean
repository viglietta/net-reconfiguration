import RouteLocalContact
import HardHull

namespace NetSpace.Triangle.Input
open Bridge ConvexUnfolding
open TriangleSemantics RationalTreeDevelopment SpatialDevelopmentCertificate
open MaskAdapter SectionI.Strong LocalRigidity

variable (x : Input) (a : x.Cut)
    (hc : (hinges a).count true + 1 = x.mesh.faces.length ∧ MaskConnected x.mesh (hinges a))
    (r : Rule) (q : Nat → Triangle ℝ)
    (tree : MaskGlued x.mesh (hinges a) q)
    (dev : ∀ i, i < x.mesh.faces.length → Develops (q i) (faceAt x.mesh i).triangle)
    (localDis : ∀ i j, i < x.mesh.faces.length → j < x.mesh.faces.length →
      Adjacent x.mesh (hinges a) i j → InteriorsDisjoint (q i) (q j))

include hc tree dev localDis

theorem local_semantics :
    x.net r a ↔ PairwiseDisjoint x.mesh.faces.length q ∧
      (r = .strict → StrongTreeChecker.StrongContact
        (records x.mesh (traversal x.mesh (hinges a))) (orderedLayout (traversal x.mesh (hinges a)) q)) := by
  have hm := BinaryTarget.meshFromData_valid _ _ x.good
  have hr := traversal_valid_of_connected _ _ hm (hingeCount a) hc.2 hc.1
  have geometric := geometric_local hm hr q tree dev localDis
  constructor
  · rintro ⟨_,_,geom,strong⟩
    have pd := geometric.mp geom
    exact ⟨pd,fun e => (contact_local hm hr q tree dev pd).mp (strong e)⟩
  · rintro ⟨pd,contact⟩
    exact ⟨hc.1,hc.2,geometric.mpr pd,fun e => (contact_local hm hr q tree dev pd).mpr (contact e)⟩

theorem local_original :
    x.net r a ↔ PairwiseDisjoint x.mesh.faces.length q ∧
      (r = .strict → ∀ i j, i < x.mesh.faces.length → j < x.mesh.faces.length → i ≠ j →
        ClosedContact.ContactGlued (q i) (q j) (fun k => MeshGlue.meshGlueB x.mesh (hinges a) i j k.val)) := by
  have hm := BinaryTarget.meshFromData_valid _ _ x.good
  have hr := traversal_valid_of_connected _ _ hm (hingeCount a) hc.2 hc.1
  rw [x.local_semantics a hc r q tree dev localDis,ordered_contact hm hr q]

end NetSpace.Triangle.Input
