import Bridge.PatchShift

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Forward.Fan
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open SectionI SectionI.TheoremT SectionI.Fib.CT SectionI.Fib.Hol
open SingleCut Chain Chain.Cuts ColumnFaces
open Chain.Patch (dart)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 500000

theorem flux (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat)
    (lf : Nat → Nat → Nat) (nb : Nat → List Nat)
    (S R : List Nat) (c : Nat) (simple : S.Nodup) (radial : R.Nodup)
    (outside : c ∉ S)
    (stars : ∀ z ∈ S, (nb z).Nodup ∧ Cyclic lf z (nb z))
    (sym : ∀ z ∈ S, ∀ w ∈ S, w ∈ nb z → z ∈ nb w)
    (matchesR : ∀ z ∈ S, z ∈ R ↔ c ∈ nb z)
    (edge : ∀ z ∈ S, ∀ w ∈ nb z, EdgeCompat pos u lf z w)
    (hinged : ∀ z ∈ S, ∀ w ∈ nb z, w ∉ S → w ≠ c →
      u (lf z w) z = u (lf w z) z ∧ u (lf z w) w = u (lf w z) w)
    (outsideR : ∀ z ∈ R, z ∉ S →
      u (lf c z) c = u (lf z c) c)
    (E : Point Rat) :
    lsum R (Phi pos u lf E (pos c) c) = qS pos u lf nb S E (pos c) := by
  let F := Phi pos u lf E (pos c)
  have splitStar (z : Nat) (hz : z ∈ S) :
      lsum (nb z) (F z) =
      lsum S (fun w => if w ∈ nb z then F z w else 0) -
        (if z ∈ R then F c z else 0) := by
    have divide (w : Nat) (hw : w ∈ nb z) :
        F z w = (if w ∈ S then F z w else 0) - (if w=c then F c z else 0) := by
      by_cases eq : w=c
      · subst w
        have h : F z c + F c z = 0 := pair_antisymm pos u lf _ _ z c (edge z hz _ hw)
        simp only [outside,ite_false,ite_true]
        grind only
      rw [ite_eq_right eq,show ∀ a : Rat, a-0=a from by intro; grind only]
      split
      · rfl
      · rename_i out
        obtain ⟨v,w'⟩ := hinged _ hz _ hw out eq
        exact hinge_zero pos u lf _ _ z w v w'
    rw [lsum_congr _ _ _ divide,lsum_sub,lsum_filter_swap _ _ (stars _ hz).1 simple,
      lsum_ite_eq _ (stars _ hz).1]
    simp only [matchesR _ hz]
  have cancel : lsum S (fun z => lsum S (fun w => if w ∈ nb z then F z w else 0)) = 0 := by
    apply lsum_antisymm
    intro z hz w hw
    by_cases h : w ∈ nb z
    · rw [ite_eq_left h,ite_eq_left (sym z hz w hw h)]
      have h' : F z w + F w z = 0 := pair_antisymm pos u lf _ _ z w (edge z hz _ h)
      grind only
    · have nh : z ∉ nb w := fun v => h (sym w hw z hz v)
      simp [h,nh]
  have complete (z : Nat) (hz : z ∈ R) :
      (if z ∈ S then F c z else 0) = F c z := by
    split
    · rfl
    · rename_i out
      have zero : dot E (sub (pos c) (pos c)) = 0 := by unfold dot sub; grind only
      rw [show F = Phi pos u lf E (pos c) by rfl,Phi,sigS,sigS,zero,outsideR _ hz out]
      grind only
  have star : lsum S (fun z => lsum (nb z) (F z)) = -qS pos u lf nb S E (pos c) := by
    unfold qS
    rw [← lsum_neg]
    apply lsum_congr
    intro z hz
    change lsum (nb z) (Phi pos u lf E (pos c) z) = _
    rw [star_sum _ _ _ _ _ _ _ (stars _ hz).2]
    grind only
  rw [lsum_congr _ _ _ splitStar,lsum_sub,cancel,lsum_filter_swap _ _ simple radial,
    lsum_congr _ _ _ complete] at star
  change lsum R (F c) = _
  grind only

theorem fan_sum (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat)
    (lf : Nat → Nat → Nat) (c : Nat) (E : Point Rat)
    {R : List Nat} {x y : Nat} (run : FanPath.via (fun a b => lf b c = lf c a) x R y) :
    lsum R (Phi pos u lf E (pos c) c) = det E (sub (u (lf c x) c) (u (lf y c) c)) := by
  induction R generalizing x with
  | nil =>
    change lf y c = lf c x at run
    rw [lsum,run]
    unfold det sub
    grind only
  | cons z zs ih =>
    have zero : dot E (sub (pos c) (pos c)) = 0 := by unfold dot sub; grind only
    rw [lsum_cons,ih run.2,Phi,sigS,sigS,zero,show lf z c = lf c x from run.1]
    unfold det sub
    grind only

end
end Bridge.Forward.Fan
