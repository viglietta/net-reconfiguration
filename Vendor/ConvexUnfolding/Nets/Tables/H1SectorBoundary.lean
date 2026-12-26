module

public import ConvexUnfolding.Nets.Tables.H1CutBoundary

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

A fired hub selects the arc opposite its parent. Only its sector's spokes
survive the sum over that sector; at the hub those spoke jumps telescope
to the displacement between literal template faces 2 and 38.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionI.H1Cert.Dual
open ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.PropW

open Classical in
noncomputable def h1Sector (par : Nat → Nat) (s : Nat) : List Nat :=
  (List.range' 3 68).filter (fun z => decide (Sec par s z))

theorem h1_sector_mem (par : Nat → Nat) (s z : Nat) : z ∈ h1Sector par s ↔ Sec par s z := by
  simp only [h1Sector,List.mem_filter,decide_eq_true_eq,List.mem_range'_1]
  constructor
  · exact And.right
  · intro hz
    exact ⟨(sec_helper hz).1,hz⟩

theorem h1_sector_ancestor {par : Nat → Nat} {s z : Nat} (hs : Sec par s z) : Anc par 3 z := by
  induction hs with
  | base hz _ hp _ =>
    have hpH : IsHelper (par _) := hp.symm ▸ (show IsHelper 3 by exact ⟨by decide,by decide⟩)
    exact hp ▸ Anc.step hz hpH
  | up hz _ _ _ _ ih => exact Anc.up hz ih

private theorem h1_forest_no_parent_in_sector (par : Nat → Nat) (hpar : IsRimForest par)
    (s : Nat) : ¬ Sec par s (par 3) := by
  intro h
  obtain ⟨ht,hlt⟩ := hpar.2
  have ha := anc_ht hlt (h1_sector_ancestor h)
  have hb := hlt 3 ⟨by decide,by decide⟩
  omega

theorem h1_sector_cut_exit (N : Nat) (m : List Bool) (j : Nat) (hj : j<13)
    (par : Nat → Nat) (hf : IsRimForest par) (hc : GuardCut N m j par)
    (s z w : Nat) (hz : Sec par s z) (hn : w∈h1Neighbours z) (hw : ¬ Sec par s w)
    (hcut : ¬ KeptM N m (guardLabel N j z) (guardLabel N j w)) :
    w=3 ∧ par z=3 ∧ arcB z=(s==1) := by
  obtain ⟨hz',hz3⟩ := sec_helper hz
  obtain ⟨hw71,_,hie⟩ := (h1_guard_neighbours z hz').2.2.2 w hn
  have hi := (transfer_ie template_good (guard_relabel N j hj) hz'.2 hw71).mpr hie
  rcases (hc z w hz'.2 hw71).mp ⟨hi,hcut⟩ with ⟨_,hp⟩ | ⟨hw',hp⟩
  · cases hz with
    | base _ _ h3 ha => exact ⟨hp ▸ h3,h3,ha⟩
    | up _ _ _ _ hsec => exact False.elim (hw (hp ▸ hsec))
  · exfalso
    by_cases hw3 : w=3
    · subst w
      exact h1_forest_no_parent_in_sector par hf s (hp.symm ▸ hz)
    · exact hw (Sec.up hw' hw3 (hp.symm ▸ hz') (hp.symm ▸ hz3) (hp.symm ▸ hz))

private theorem h1_hub_spoke_kept (N : Nat) (m : List Bool) (j : Nat) (hj : j<13)
    (par : Nat → Nat) (hc : GuardCut N m j par) (s z : Nat)
    (hpar : arcB (par 3) = !(s==1)) (hn : z ∈ h1Neighbours 3)
    (ha : arcB z = (s==1)) (hz : ¬ Sec par s z) :
    KeptM N m (guardLabel N j 3) (guardLabel N j z) := by
  apply Classical.byContradiction
  intro hcut
  obtain ⟨hz71,_,hie⟩ := (h1_guard_neighbours 3 ⟨by decide,by decide⟩).2.2.2 z hn
  have hi := (transfer_ie template_good (guard_relabel N j hj) (by decide : 3<71) hz71).mpr hie
  rcases (hc 3 z (by decide) hz71).mp ⟨hi,hcut⟩ with ⟨_,hp⟩ | ⟨hzh,hp⟩
  · rw [hp,ha] at hpar
    cases h : (s==1) <;> simp [h] at hpar
  · exact hz (Sec.base hzh (fun h => hie.1 h.symm) hp ha)

/-- Sector stars reduce to the reversed jumps at the selected hub spokes. -/
theorem h1_sector_holonomy (N : Nat) (m : List Bool) (j : Nat) (hj : j<13)
    (par : Nat → Nat) (hf : IsRimForest par) (hc : GuardCut N m j par) (s : Nat)
    (hpar : arcB (par 3) = !(s==1))
    (p : Nat → Point Rat) (u : Nat → Nat → Point Rat)
    (hglue : ∀ z, IsHelper z → ∀ w ∈ h1Neighbours z,
      KeptM N m (guardLabel N j z) (guardLabel N j w) →
      u (h1LeftFace z w) z = u (h1LeftFace w z) z ∧ u (h1LeftFace z w) w = u (h1LeftFace w z) w)
    (hcomp : ∀ z, IsHelper z → ∀ w ∈ h1Neighbours z, IsHelper w → Hol.EdgeCompat p u h1LeftFace z w)
    (e : Point Rat) :
    Hol.lsum (h1Neighbours 3) (fun z => if arcB z = (s==1) then
        Hol.Phi p u h1LeftFace e (p 3) 3 z else 0) =
      Hol.qS p u h1LeftFace h1Neighbours (h1Sector par s) e (p 3) := by
  classical
  let S := h1Sector par s
  let nb := h1Neighbours
  let φ := Hol.Phi p u h1LeftFace e (p 3)
  have hS : S.Nodup := (show (List.range' 3 68).Nodup by decide).filter _
  have mem (z : Nat) : z∈S ↔ Sec par s z := h1_sector_mem par s z
  have hz (z : Nat) (h : z∈S) := (sec_helper ((mem z).mp h)).1
  have h3 : IsHelper 3 := ⟨by decide,by decide⟩
  have no3 : 3∉S := fun h => sec_three ((mem 3).mp h)
  have symm (z w : Nat) (h : IsHelper z) (hn : w∈nb z) (h' : IsHelper w) : z∈nb w :=
    ((h1_guard_neighbours z h).2.2.2 w hn).2.1 h'
  have zero_of_keep (z w : Nat) (h : IsHelper z) (hn : w∈nb z)
      (hk : KeptM N m (guardLabel N j z) (guardLabel N j w)) : φ z w=0 :=
    Hol.hinge_zero p u h1LeftFace e (p 3) z w (hglue z h w hn hk).1 (hglue z h w hn hk).2
  have split (z : Nat) (h : z∈S) : Hol.lsum (nb z) (φ z) =
      Hol.lsum S (fun w => if w∈nb z then φ z w else 0) +
        (if z∈nb 3 then -φ 3 z else 0) := by
    have full (w : Nat) (hn : w∈nb z) : φ z w =
        (if w∈S then φ z w else 0) + (if w=3 then φ z 3 else 0) := by
      by_cases hw : w∈S
      · have hn3 : w≠3 := fun eq => no3 (eq ▸ hw)
        simp [hw,hn3,Rat.add_zero]
      · by_cases h3w : w=3
        · simp [h3w,no3,Rat.zero_add]
        · have hk : KeptM N m (guardLabel N j z) (guardLabel N j w) := by
            apply Classical.byContradiction
            intro hnkeep
            exact h3w (h1_sector_cut_exit N m j hj par hf hc s z w ((mem z).mp h) hn
              (fun hsec => hw ((mem w).mpr hsec)) hnkeep).1
          simp [hw,h3w,zero_of_keep z w (hz z h) hn hk,Rat.add_zero]
    have hnd := (h1_guard_neighbours z (hz z h)).1
    rw [Hol.lsum_congr _ _ _ full,Hol.lsum_add,Hol.lsum_filter_swap (nb z) S hnd hS,
      Hol.lsum_ite_eq (nb z) hnd 3]
    by_cases hzn : 3∈nb z
    · have hdn := symm z 3 (hz z h) hzn h3
      have ha := Hol.pair_antisymm p u h1LeftFace e (p 3) z 3 (hcomp z (hz z h) 3 hzn h3)
      simp only [if_pos hzn,if_pos hdn]
      grind only
    · have hdn : z∉nb 3 := fun h3n => hzn (symm 3 z h3 h3n (hz z h))
      simp only [if_neg hzn,if_neg hdn]
  have cancel : Hol.lsum S (fun z => Hol.lsum S (fun w => if w∈nb z then φ z w else 0)) = 0 := by
    apply Hol.lsum_antisymm
    intro z h w h'
    by_cases hn : w∈nb z
    · have hn' := symm z w (hz z h) hn (hz w h')
      simp only [if_pos hn,if_pos hn']
      have hanti : φ z w+φ w z=0 := Hol.pair_antisymm p u h1LeftFace e (p 3) z w
        (hcomp z (hz z h) w hn (hz w h'))
      grind only
    · have hn' : z∉nb w := fun hwz => hn (symm w z (hz w h') hwz (hz z h))
      simp [hn,hn']
  have star : Hol.lsum S (fun z => Hol.lsum (nb z) (φ z)) =
      -Hol.qS p u h1LeftFace nb S e (p 3) := by
    unfold Hol.qS
    rw [← Hol.lsum_neg]
    apply Hol.lsum_congr
    intro z h
    have eq := Hol.star_sum p u h1LeftFace e (p 3) z (nb z) (h1_guard_neighbours z (hz z h)).2.2.1
    change Hol.lsum (nb z) (Hol.Phi p u h1LeftFace e (p 3) z) = _
    rw [eq]
    grind
  have harc (z : Nat) (hn : z∈nb 3) :
      (if z∈S then -φ 3 z else 0) = -(if arcB z=(s==1) then φ 3 z else 0) := by
    by_cases hs : z∈S
    · by_cases ha : arcB z=(s==1)
      · simp only [if_pos hs,if_pos ha]
      · have hn' := symm 3 z h3 hn (hz z hs)
        have hk : KeptM N m (guardLabel N j z) (guardLabel N j 3) := by
          apply Classical.byContradiction
          intro hcut
          exact ha (h1_sector_cut_exit N m j hj par hf hc s z 3 ((mem z).mp hs) hn'
            sec_three hcut).2.2
        have hk' := keptM_symm N m _ _ hk
        simp [hs,ha,zero_of_keep 3 z h3 hn hk']
    · by_cases ha : arcB z=(s==1)
      · have hk := h1_hub_spoke_kept N m j hj par hc s z hpar hn ha (fun h => hs ((mem z).mpr h))
        simp [hs,ha,zero_of_keep 3 z h3 hn hk]
      · simp [hs,ha]
  rw [Hol.lsum_congr _ _ _ split,Hol.lsum_add,cancel,Rat.zero_add,
    Hol.lsum_filter_swap S (nb 3) hS (h1_guard_neighbours 3 h3).1,
    Hol.lsum_congr _ _ _ harc,Hol.lsum_neg] at star
  grind only

/-- Face 2 is stored as (0,4,3), and face 38 as (3,14,15).
The two complementary arc sums are opposite differences of their hub displacements. -/
theorem h1_arc_telescope (p : Nat → Point Rat) (u : Nat → Nat → Point Rat)
    (e : Point Rat) (s : Nat) :
    Hol.lsum (h1Neighbours 3) (fun z => if arcB z=(s==1) then
      Hol.Phi p u h1LeftFace e (p 3) 3 z else 0) =
      (if s==1 then -1 else 1 : Rat)*det e (sub (u 38 3) (u 2 3)) := by
  have hnp : h1Neighbours 3 = [2,0,4,5,1,11,17,14,15,48,49,47,16,50,52,51] := by decide +kernel
  have key (z) : Hol.Phi p u h1LeftFace e (p 3) 3 z =
      det e (u (h1LeftFace z 3) 3) - det e (u (h1LeftFace 3 z) 3) := by
    simp only [Hol.Phi,Hol.sigS,sub,dot,Rat.sub_self,Rat.mul_zero,Rat.add_zero]
  have h2 : Hol.Phi p u h1LeftFace e (p 3) 3 2 =
      det e (u 21 3) - det e (u 1 3) := key 2
  have h0 : Hol.Phi p u h1LeftFace e (p 3) 3 0 =
      det e (u 1 3) - det e (u 2 3) := key 0
  have h4 : Hol.Phi p u h1LeftFace e (p 3) 3 4 =
      det e (u 2 3) - det e (u 36 3) := key 4
  have h5 : Hol.Phi p u h1LeftFace e (p 3) 3 5 =
      det e (u 36 3) - det e (u 9 3) := key 5
  have h1 : Hol.Phi p u h1LeftFace e (p 3) 3 1 =
      det e (u 9 3) - det e (u 15 3) := key 1
  have h11 : Hol.Phi p u h1LeftFace e (p 3) 3 11 =
      det e (u 15 3) - det e (u 37 3) := key 11
  have h17 : Hol.Phi p u h1LeftFace e (p 3) 3 17 =
      det e (u 37 3) - det e (u 41 3) := key 17
  have h14 : Hol.Phi p u h1LeftFace e (p 3) 3 14 =
      det e (u 41 3) - det e (u 38 3) := key 14
  have h15 : Hol.Phi p u h1LeftFace e (p 3) 3 15 =
      det e (u 38 3) - det e (u 39 3) := key 15
  have h48 : Hol.Phi p u h1LeftFace e (p 3) 3 48 =
      det e (u 39 3) - det e (u 43 3) := key 48
  have h49 : Hol.Phi p u h1LeftFace e (p 3) 3 49 =
      det e (u 43 3) - det e (u 44 3) := key 49
  have h47 : Hol.Phi p u h1LeftFace e (p 3) 3 47 =
      det e (u 44 3) - det e (u 42 3) := key 47
  have h16 : Hol.Phi p u h1LeftFace e (p 3) 3 16 =
      det e (u 42 3) - det e (u 40 3) := key 16
  have h50 : Hol.Phi p u h1LeftFace e (p 3) 3 50 =
      det e (u 40 3) - det e (u 45 3) := key 50
  have h52 : Hol.Phi p u h1LeftFace e (p 3) 3 52 =
      det e (u 45 3) - det e (u 46 3) := key 52
  have h51 : Hol.Phi p u h1LeftFace e (p 3) 3 51 =
      det e (u 46 3) - det e (u 21 3) := key 51
  cases h : (s==1) <;> simp [hnp,Hol.lsum,arcB,h,
    h2,h0,h4,h5,h1,h11,h17,h14,h15,h48,h49,h47,h16,h50,h52,h51,det,sub] <;> grind

end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_sector_holonomy
#print axioms ConvexUnfolding.SectionJ.Registered.h1_arc_telescope
