import Bridge.WithinGauge
import Bridge.EmitCrossCosts
import Bridge.EmitReserve

namespace Bridge.Forward.Within
open ConvexUnfolding TriangleSemantics PlaneRigidity MaskAdapter MaskPermutation
open SectionI SectionI.PropW SectionI.PropW.Rows SectionI.PropW.FlatBind
open SectionI.PropW.FlatSep SectionJ.Canonical
open SectionH.CountingExterior.ExteriorMesh

open SectionI.PropW.IdentCore SectionI.Interface
open SingleCut SectionJ.TheoremT.SourcePhase
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

open Chain
open Chain.Cuts hiding Table
open RationalTreeDevelopment SectionI.Fib
variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    {p q H C A k f : Nat} {mask : List Bool}

open ConnectedDevelopment CanonicalTreeUnfolding
open SectionH.CountingExterior.ExteriorDecode

open SectionJ.Development
variable {reg} (w : Table) (z : Scene I reg p q H C A k f mask)
    {L : Nat} (fine : Precision I.problem p q L) (l : Live reg mask)

open SectionI.TheoremT SectionC.DyadicBounds GuardErrors

abbrev drawing := pull reg w z.actual
abbrev vectors := velocity reg w z.speed
abbrev loss := CornerBounds.loss (t k) z.B

include fine l in
theorem control :
    CorTF w.n (drawing w z) (wPhysicalTriangle w.fc) (vectors w z)
      (AdmW 4) (loss z) (loss z) := by
  have est : CornerBounds.Bounds w.n (drawing w z) (wPhysicalTriangle w.fc) (vectors w z)
      (t k) (t k * t k * z.B) z.B z.B := by
    refine ⟨z.bound.pos,z.bound.err,z.bound.rad,z.bound.vel,?_,?_,?_⟩
    · intro i hi r
      rw [← placement w z fine l i hi,drawing,pull,pull,corner_permute,corner_permute]
      exact z.bound.near _ (limit reg w hi) _
    · intro i hi r
      rw [← placement w z fine l i hi,pull,corner_permute]
      exact z.bound.here _ (limit reg w hi) _
    · intro i hi r
      exact z.bound.speed _ (limit reg w hi) _
  exact CornerBounds.uniform est z.small

theorem recover {i j : Nat} (a : Drawing.Apart (drawing w z i) (drawing w z j)) :
    Drawing.Apart (z.actual (face reg (w.loc i))) (z.actual (face reg (w.loc j))) := by
  obtain ⟨E,o,x,y⟩ := a
  refine ⟨E,o,?_,?_⟩
  · intro r
    simpa only [drawing,pull,corner_permute,inverse_index] using x ((rot reg w i).inverse.index r)
  · intro r
    simpa only [drawing,pull,corner_permute,inverse_index] using y ((rot reg w j).inverse.index r)

set_option exponentiation.threshold 1024
theorem reserve {T : Rat} {N : Nat} (pos : 0 < T) (upper : T ≤ power N) :
    radius (130+(N+N+1998)) ≤ wVScale * (muC * (1/T * (1/T))/2) := by
  rw [Chain.radius_plus]
  have eq : radius 1997/(2*(T*T)) = muC * (1/T * (1/T))/2 := by
    change muC/(2*(T*T)) = _
    simp only [Rat.div_def,Rat.inv_mul_rev,Rat.one_mul]
    grind only
  have small := margin_bound pos upper
  rw [eq] at small
  exact Rat.mul_le_mul_of_nonneg_left small (radius_nonneg 130)

include fine in
theorem accuracy (space : 2*Padded.count I.problem+3500 ≤ f) :
    loss z < 1/power 3500 ∧ loss z < wVScale * (rowMargin (Padded.T I.problem) / 2) := by
  have upper : (Padded.T I.problem:Rat) ≤ power (2*Padded.count I.problem) := by
    unfold power
    exact_mod_cast bound_T I.problem fine.two
  have pos : 0 < (Padded.T I.problem:Rat) := Rat.natCast_pos.mpr (LoadScale.positive _ _ _)
  refine ⟨z.reserve 3500 (by unfold fractionBits; omega),?_⟩
  have a := z.reserve (130+(2*Padded.count I.problem+2*Padded.count I.problem+1998))
    (by unfold fractionBits; omega)
  have b := reserve pos upper
  unfold loss rowMargin
  grind only

end
end Bridge.Forward.Within
