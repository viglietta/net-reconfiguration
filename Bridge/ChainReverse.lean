import Bridge.ChainHelperCharges
import Bridge.CutSelect

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter SectionC.DyadicBounds
open SingleCut GuardErrors

noncomputable section
set_option maxHeartbeats 900000
variable {m n H C A k p q L f : Nat} {Q : Nat → RationalArea.Q3}
    {D : BinaryTarget.Data} {M : Mesh}
    (I : Instance n) (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (fine : Precision I.problem p q L) (base : unit_base D)
    (close : Close D (GuardReady.chart I p q H) Q C A k)
    (enough : Enough M.faces.length C A k (digits (Padded.count I.problem)
      (fractionBits (Padded.count I.problem) f + 150)))
    (fbig : FanPath.capBits (Padded.count I.problem) M C A ≤ f)

include reg fine close fbig

theorem windows : Windows I reg p q H C A k f := by
  unfold Windows
  intro h mask route locked X Lay V B frame bound c hc
  have root : c < 3 := by omega
  have up := upper reg route fine frame locked
  obtain ⟨y,l,sel,rim⟩ := FanPath.obtain_rim reg route frame fine locked root
    (FanPath.selections reg mask route locked c root)
  exact ⟨⟨y,sel.candidate,FanPath.links I.problem,FanPath.fallback reg mask,
    l.map (fixed I.problem),rim,FanPath.sides reg route fine frame locked hc sel.candidate,
    FanPath.charges I p q _ H reg route frame up root sel,
    FanPath.cap I reg route fine close frame bound root sel fbig⟩⟩

include base enough

theorem reverse_data (rows : Padded.Labels I.problem m) (test : Masks.Mask m → Bool)
    (edges : Sequence.Matches I.problem rows (frameOf reg)) :
    ChainRoots.Data I.problem rows test (Sequence.numbering I.problem rows
      (frameOf reg) test (Sequence.frame_size I.problem _ rfl) edges) p q L :=
  root_data I reg fine base close enough rows test edges (windows I reg fine close fbig)

end
end Bridge.Chain.Cuts
