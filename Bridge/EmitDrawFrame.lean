import Bridge.EmitFinish
import Bridge.ChainRootData

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionC.DyadicBounds SingleCut
open Chain.Cuts GuardErrors

noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 500000
variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh}
    (I : Instance n) (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (p q H C A k f : Nat) (mask : List Bool)

structure Scene where
  X : Nat → Triangle Rat
  Lay : Nat → Triangle Rat
  V : Nat → Fin 3 → Point Rat
  B : Rat
  route : RouteValid M mask (traversal M mask)
  frame : InFrame I.problem D M mask p q
    (fixedHeights (Padded.count I.problem) H I) X Lay V (t k) B
  size : B ≤ 5*power (frameBits M C A)
  small : t k ≤ 1
  gap : 2*CornerBounds.loss (t k) B < Chain.unit I.problem/64
  prec : CornerBounds.loss (t k) B < radius (fractionBits (Padded.count I.problem) f + 150)
  conn : Joined reg mask

abbrev hinges (a : SingleCut.Column.Seats (Sum (Fin n) Bool))
    (j : SingleCut.Column.Switches (Slots.Item I.problem.cnf)) :=
  RowConnectivity.word (frameOf reg) (ExteriorRoute.outside reg.join) I rfl a j

abbrev fits (a : SingleCut.Column.Seats (Sum (Fin n) Bool))
    (j : SingleCut.Column.Switches (Slots.Item I.problem.cnf)) :=
  Assembled.inRange I reg.join (ExteriorRoute.outside reg.join) a j

namespace Scene
variable {I reg p q H C A k f mask} (z : Scene I reg p q H C A k f mask)

abbrev actual := originalLayout (traversal M mask) z.X
abbrev reference := originalLayout (traversal M mask) z.Lay
abbrev speed := GuardTree.restore (traversal M mask) z.V

theorem bound :
    CornerBounds.Bounds M.faces.length z.actual z.reference z.speed
      (t k) (t k*t k*z.B) z.B z.B :=
  GuardTree.pull_bounds z.route z.frame.bound

end Scene

variable {p q H C A k f} {L : Nat} {Q : Nat → RationalArea.Q3}

theorem scene (fine : Chain.Precision I.problem p q L) (base : unit_base D)
    (close : Close D (GuardReady.chart I p q H) Q C A k)
    (enough : Enough M.faces.length C A k
      (digits (Padded.count I.problem) (fractionBits (Padded.count I.problem) f + 150)))
    (a : SingleCut.Column.Seats (Sum (Fin n) Bool))
    (j : SingleCut.Column.Switches (Slots.Item I.problem.cnf)) :
    Nonempty (Scene I reg p q H C A k f (hinges I reg a j)) := by
  have valid := (HullEdgeIncidence.meshFromData_decomposition D M reg.mesh).2.2.2
  have route := ExteriorRoute.route reg.join reg.attachment valid I rfl a j
  have conn : Joined reg (hinges I reg a j) :=
    LinkConnectivity.connected _ (RowConnectivity.batches (frameOf reg)
      (ExteriorRoute.outside reg.join) I rfl a j)
  obtain ⟨X,Lay,V,B,frame,size,small,gap,prec⟩ :=
    sized I reg fine base close enough route conn
  exact ⟨⟨X,Lay,V,B,route,frame,size,small,gap,prec,conn⟩⟩

end
end Bridge.Forward
