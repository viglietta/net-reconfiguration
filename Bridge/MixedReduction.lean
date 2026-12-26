import Bridge.MixedCases

namespace Bridge.Forward.Mixed
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Ext SectionI.TheoremT SectionI.PropW
open SectionC.DyadicBounds SectionC.SourcePlacement SectionK.ExteriorGrid SectionK.MixedFaces
open SectionH.CountingExterior.ExteriorMesh SectionJ.Registered SectionJ.TheoremT.SourcePhase
open SingleCut Chain.Cuts
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 16000

variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
    (z : Scene I reg p q H C A k f mask)

def Split (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (mask : List Bool) (u : Face) (j : Nat) :=
  Strong.PairClasses.Unglued M mask (faceNo D u) (reg.join.face j)

def Paid (u : Face) (j : Nat) :=
  Drawing.Apart (z.actual (faceNo D u)) (z.actual (reg.join.face j))

def TopRows := ∀ c j u, Upper c j → listed I u → ¬ onFace u 2 →
  (Across c u ∨ u = cap (Sequence.flags I.problem) 4) → Split reg mask u j → Paid z u j

def BottomRows := ∀ c j u, Lower c j → listed I u →
  (Across c u ∨ u = cap (Sequence.flags I.problem) c) → Split reg mask u j → Paid z u j

def Leaves := ∀ c j u, Leaf c j → listed I u → Across c u → Paid z u j

theorem all {L : Nat} (fine : Chain.Precision I.problem p q L)
    (ready : Canonical reg mask) (qbig : 2000 ≤ q) (fbig : 1200 ≤ f)
    (protect : Protected z) (top : TopRows z) (bottom : BottomRows z)
    (leaves : Leaves z) : z.Mixed := by
  intro i hi j hj _ un
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
  rcases shape_cases hu with ⟨a,ha,rfl,like⟩|⟨c,hc,ac⟩
  · cases h : commonRoot (shape a) (F0 j) with
    | false => exact far z fine ready qbig fbig hu (by omega) like hj h
    | true =>
      rcases cap_rows ha hj h with e|⟨_,lo⟩|⟨rfl,c,up⟩
      · exact protect a j ha (upper_index hj h) e un
      · exact bottom a j _ lo hu (.inr rfl) un
      · have no : ¬ onFace (cap (Sequence.flags I.problem) 4) 2 := by
          intro has
          obtain ⟨r,eq⟩ := like 2 has
          rcases fin3_cases r with rfl|rfl|rfl
          · exact (by decide +kernel : limit 2 ≠ sample 4 0) eq
          · exact (by decide +kernel : limit 2 ≠ sample 4 1) eq
          · exact (by decide +kernel : limit 2 ≠ sample 4 2) eq
        exact top c j _ up hu no (.inr rfl) un
  · cases h : commonRoot (shape (2+c)) (F0 j) with
    | false => exact far z fine ready qbig fbig hu (by omega) (strip_like hc ac) hj h
    | true =>
      rcases strip_rows hc hj h with up|lo|ex
      · exact top c j _ up hu (fun m => by have := ac 2 m (by decide); omega) (.inl ac) un
      · exact bottom c j _ lo hu (.inl ac) un
      · exact leaves c j _ ex hu ac

end
end Bridge.Forward.Mixed
