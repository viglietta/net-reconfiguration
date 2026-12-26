import Bridge.WithinAccuracy
import Bridge.WithinCarried
import Bridge.WithinClasses

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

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

open SectionI.TheoremT SectionI.PropW.BindData SectionC.DyadicBounds

private theorem w_int_gap (z : Int) (D C v : Rat) (hd : 0<D) (hc : C<1/(D*D)) (hv : (z:Rat)=D*D*v)
    (hz : 0<z) : C<v := by
  have hD := Rat.mul_pos hd hd
  have h1 : (1:Rat)≤(z:Rat) := (Rat.intCast_le_intCast.mpr (show (1:Int)≤z by omega))
  have he : (1/(D*D))*(D*D)=1 := by have := Rat.ne_of_gt hD; grind
  have hc' := Rat.mul_lt_mul_of_pos_right hc hD
  rw [he] at hc'
  exact (Rat.mul_lt_mul_left hD).mp (by rw [← hv]; grind)

variable (space : 2*Padded.count I.problem+3500 ≤ f)
include l fine space

theorem moving (a b i j tag : Nat) (ha : a < w.n) (hb : b < w.n) (na : a < 2048) (nb : b < 2048)
    (hi : i < 3) (hj : j < 3) (ht : tag < 12)
    (h : let d := isd (wNearAxis w.fc a b (tag+2)) (pt (cid w.fc a i)) (pt (cid w.fc b j))
      0 < d ∨ (d = 0 ∧ rowMargin (Padded.T I.problem)/2 < rowC w.fc
        (computed w I p q H) (wPackedRow a b i j tag))) :
    0 < wAxisValue (wNatPosition (drawing w z)) a b tag i j := by
  let P := wNatPosition (wPhysicalTriangle w.fc)
  let V := wNatVector (vectors w z)
  let J : Rat := denB
  let d := isd (wNearAxis w.fc a b (tag+2)) (pt (cid w.fc a i)) (pt (cid w.fc b j))
  have hd : 0 < J := by decide +kernel
  have hw : (d:Rat) = J*J*wAxisValue P a b tag i j :=
    (w_integer_axis_value w.fc a b i j tag).symm.trans
      (w_area_scale J (cpt w.fc) P (w_layout_raw_positions w.fc) a b tag i j hi hj)
  obtain ⟨hc,hg⟩ := accuracy z fine space
  obtain ⟨hC,hΓ⟩ := w_edge_thresholds _ _ (Padded.T I.problem) (LoadScale.positive _ _ _) hc hg
  apply w_cort_axis w.n _ _ _ _ _ (control w z fine l) a b tag i j ha hb
  rcases h with h|⟨h0,hs⟩
  · exact .inl (w_int_gap d J _ _ hd hC hw h)
  · have e : d = 0 := h0
    rw [e] at hw
    have hp : wAxisValue P a b tag i j = 0 :=
      (Rat.mul_eq_zero.mp hw.symm).resolve_left (Rat.ne_of_gt (Rat.mul_pos hd hd))
    obtain ⟨hA,hB,_⟩ := w_unpack_row a b i j tag na nb hi hj ht
    have hz := w_packed_base_zero w.fc a b i j tag na nb hi hj ht h0
    obtain ⟨α,β,eq⟩ := gauge w z fine l
    have hl : rowMargin (Padded.T I.problem)/2 <
        rowC w.fc (field w z) (wPackedRow a b i j tag) := by
      rw [w_matched_row w.fc _ (computed w I p q H) α β w.n _ (by rwa [hA]) (by rwa [hB])
        (fun r s hr h => eq r hr s h) hz]
      exact hs
    rw [w_packed_diff w.fc _ a b i j tag na nb hi hj ht,
      w_diff_scale J (Rat.ne_of_gt hd) (cpt w.fc) P (field w z) V
        (w_layout_raw_positions w.fc) (fun _ _ _ => rfl) a b tag i j hi hj] at hl
    exact .inr ⟨hp,by change loss z < wAxisDiff P V a b tag i j; grind only⟩

theorem profile (rep : Nat → Nat → Nat) (lookup : Nat → Nat) (m : Nat)
    (hr : ∀ r, r < m → rowMargin (Padded.T I.problem)/2 < rowC w.fc (computed w I p q H) (lookup r))
    (a b code : Nat) (ha : a < w.n) (hb : b < w.n) (na : a < 2048) (nb : b < 2048)
    (apart : Separate rep a b) (ht : code%16 < 12)
    (hp : (List.range 3).all (fun i => (List.range 3).all
      (fun j => wProfileCell w.fc rep lookup m a b code i j)) = true) :
    Drawing.Apart (drawing w z a) (drawing w z b) := by
  apply nine (wEdgeVector (wNatPosition (drawing w z)) a b (code%16))
  intro i j
  rw [w_axis_side]
  apply moving w z fine l space a b i.val j.val _ ha hb na nb i.isLt j.isLt ht
  have cell := List.all_eq_true.mp (List.all_eq_true.mp hp _
    (List.mem_range.mpr i.isLt)) _ (List.mem_range.mpr j.isLt)
  simp only [wProfileCell,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at cell
  rcases cell with h|⟨hz,⟨pos,lim,e⟩|⟨_,mate⟩⟩
  · exact .inl h
  · refine .inr ⟨hz,?_⟩
    rw [← e]
    exact hr _ (by omega)
  · split at mate
    · exact (apart.no_mate _ i.isLt mate).elim
    · exact (apart.flip.no_mate _ j.isLt mate).elim

end
end Bridge.Forward.Within
