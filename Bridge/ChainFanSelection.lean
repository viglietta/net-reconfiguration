import Bridge.ChainFanRim

namespace Bridge.Chain.Cuts.FanPath
open ConvexUnfolding MaskAdapter SectionH.CountingExterior.ExteriorMesh
open SingleCut

variable {ι : Type} {d : Problem ι} {D : BinaryTarget.Data} {M : Mesh}

def Selection (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (mask : List Bool) (c : Nat) : Prop :=
  ∃ y l, Boundary c y l ∧
    ∀ a ∈ l, ∀ b ∈ outerNb a, b ∉ l → ¬ (a = c ∧ b = y) →
      ∃ z, z < 2697 ∧ Hinge.Pair (E0 z).1 (E0 z).2 a b ∧ mask.getD (reg.join.edge z) false = true

def Selections (reg : RegisteredPatch.Body D M (Sequence.flags d) id) : Prop :=
  ∀ mask, RouteValid M mask (traversal M mask) → (frameOf reg).Locked mask →
    ∀ c, c < 3 → Selection reg mask c

end Bridge.Chain.Cuts.FanPath
