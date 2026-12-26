import Bridge.MixedTravel

namespace Bridge.Forward.Mixed
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Ext SectionI.TheoremT SectionI.PropW
open SectionC.DyadicBounds SectionC.SourcePlacement SectionK.ExteriorGrid SectionK.MixedFaces
open SectionH.CountingExterior.ExteriorMesh SectionJ.Registered SectionJ.TheoremT.SourcePhase
open SingleCut Chain.Cuts
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
open Fan Fan.Root Chain Chain.Cuts.FanPath
open CanonicalTreeUnfolding ConnectedDevelopment SectionI.Strong
open GuardErrors MeshGlue

def Slope (down : Bool) (E : Point Rat) := n1 E ≤ 16 ∧ if down then 1 ≤ E.1 else E.1 ≤ -1

def origin (down : Bool) (c : Nat) := if down then 4 else c

def reversePass (down : Bool) (c : Nat) : Bool := if down then c == 0 else c == 1

theorem cap_ok (down : Bool) {c : Nat} (hc : c < 2) :
    origin down c = 0 ∨ origin down c = 1 ∨ origin down c = 4 := by
  unfold origin
  split <;> omega

theorem cap_has (fs : List Bool) (down : Bool) {c : Nat} (hc : c < 2) :
    onFace (cap fs (origin down c)) c := by
  cases down <;> rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;>
    simp [origin,onFace,cap,Bridge.Column.corner]

private theorem extremal {fs : List Bool} {c : Nat} {u w : Face}
    (p : Pass fs c u w) :
    (∃ v, 3 ≤ v ∧ Patch.dart u v c) ∧ (∃ v, 3 ≤ v ∧ Patch.dart w c v) := by
  induction p with
  | one h _ f _ g =>
    have lim := (source_simple _ _).2 _ h
    exact ⟨⟨_,lim,f⟩,⟨_,lim,g⟩⟩
  | trans _ _ h g => exact ⟨h.1,g.2⟩

theorem from_cap (down : Bool) {fs : List Bool} {u : Face} {c : Nat} (hc : c < 2)
    (hu : u ∈ ColumnFaces.faces fs) (cu : onFace u c) (ne : u ≠ cap fs (origin down c)) :
    let w := cap fs (origin down c)
    if reversePass down c then Pass fs c w u else Pass fs c u w := by
  intro w
  have pair := ordered (by omega : c < 3) hu cu (cap_list fs (cap_ok down hc)) (cap_has fs down hc) ne
  have ls := (Bridge.Column.built fs).2.1
  split
  · apply pair.resolve_left
    intro h
    obtain ⟨v,low,g⟩ := (extremal h).2
    cases down <;> rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;>
      simp only [reversePass,origin,cap,Patch.dart] at * <;> grind only
  · apply pair.resolve_right
    intro h
    obtain ⟨v,low,g⟩ := (extremal h).1
    cases down <;> rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;>
      simp only [reversePass,origin,cap,Patch.dart] at * <;> grind only

private theorem dot_control (E : Point Rat) (x : Point Rat) (norm : n1 E ≤ 16)
    (err : n1 x ≤ 2*radius 2000) : dot E x ≤ 1/64 := by
  have b : (dot E x).abs ≤ n1 E * n1 x := by
    have e : dot E x = det E (-x.2,x.1) := by simp only [dot,det]; grind only
    rw [e]
    simpa only [n1,Rat.abs_neg,Rat.add_comm x.2.abs] using det_abs_le E (-x.2,x.1)
  have h := Rat.le_trans (le_abs _) (Rat.le_trans b
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left err (n1_nonneg E))
      (Rat.mul_le_mul_of_nonneg_right norm (by decide +kernel))))
  exact Rat.le_trans h (by decide +kernel)

theorem outward {ι : Type} {d : Problem ι} {p q L c : Nat} (fine : Precision d p q L)
    (qbig : 2000 ≤ q) (hc : c < 2) (E : Point Rat) (norm : n1 E ≤ 16)
    (dx : if c = 0 then E.1 ≤ -1 else 1 ≤ E.1) :
    ∀ i, Here d i → 1/16 ≤ dot E (sub (position d p q c) (position d p q i)) := by
  intro i hi
  have hv := here_iff.mp hi
  have err : n1 (sub (position d p q i) (1/2,centerY)) ≤ 2*radius 2000 := by
    have e := displacement (fun _ => 0) fine i hv.2
    rw [centre hv.1,Holonomy.pos,points,Patch.positions,ite_eq_left hv.2] at e
    apply Rat.le_trans e
    have := radius_mono _ _ qbig
    grind only
  have small := dot_control _ _ norm err
  have e : dot E (sub (position d p q c) (position d p q i)) =
      dot E (sub (position d p q c) (1/2,centerY)) -
      dot E (sub (position d p q i) (1/2,centerY)) := by
    simp only [dot,sub]
    grind only
  rw [e]
  have hy := le_abs E.2
  have hx := abs_nonneg' E.1
  unfold n1 at norm
  have t := Rat.mul_le_mul_of_nonneg_right (show E.2 ≤ 16 by grind only)
    (by decide +kernel : 0 ≤ centerY)
  have m : 16*centerY ≤ 1/64 := by decide +kernel
  have gap : 1/4 ≤ dot E (sub (position d p q c) (1/2,centerY)) := by
    rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
    · rw [position,Chain.Patch.left]
      change 1/4 ≤ dot E (sub (0,0) (1/2,centerY))
      simp only [dot,sub,ite_true] at dx ⊢
      grind only
    · rw [position,Chain.Patch.right]
      change 1/4 ≤ dot E (sub (1,0) (1/2,centerY))
      simp only [dot,sub,show ¬ (1:Nat) = 0 by decide,ite_false] at dx ⊢
      grind only
  grind only

variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
    (z : Scene I reg p q H C A k f mask)

theorem advance {L : Nat} (fine : Precision I.problem p q L)
    (qbig : 2000 ≤ q) (routing : Routing.At (reg.full.kept mask) (Sequence.flags I.problem))
    {u : Face} {c : Nat} (hc : c < 2) (hu : listed I u) (cu : onFace u c)
    {down : Bool} (E : Point Rat) (slope : Slope down E) :
    let w := cap (Sequence.flags I.problem) (origin down c)
    Same D M mask c u w ∨ 0 < PropW.side E (X z w c) (X z u c) := by
  intro w
  by_cases h : u = w
  · subst u; exact .inl (.refl _)
  have tm := from_cap down hc hu cu h
  have hw := cap_list (Sequence.flags I.problem) (cap_ok down hc)
  have cw := cap_has (Sequence.flags I.problem) down hc
  have norm := slope.1
  have sign := slope.2
  dsimp only at tm
  split at tm
  · let F := smul (-1) E
    have nF : n1 F ≤ 16 := by simpa only [F,n1,smul,Rat.neg_mul,Rat.one_mul,Rat.abs_neg] using norm
    have dx : if c = 0 then F.1 ≤ -1 else 1 ≤ F.1 := by
      cases down <;> rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;>
        simp [reversePass,F,smul] at * <;> grind only
    rcases travel z fine routing hc hw hu cw cu tm F (by grind only)
      (outward fine qbig hc F nF dx) with same|gap
    · exact .inl same.symm
    right
    change 0 < PropW.side F (X z u c) (X z w c) at gap
    simp only [F,PropW.side,det,sub,smul] at gap ⊢
    grind only
  · have dx : if c = 0 then E.1 ≤ -1 else 1 ≤ E.1 := by
      cases down <;> rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;>
        simp [reversePass] at * <;> grind only
    exact travel z fine routing hc hu hw cu cw tm E (by grind only) (outward fine qbig hc E norm dx)

end
end Bridge.Forward.Mixed
