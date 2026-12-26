module

public import ConvexUnfolding.Nets.Labels.RootTable

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Corrected incident faces on all registered disk stars

The three root rows are assembled from the source ports, the corrected small
root table, and symmetry with the existing source and fixed stars. The final
theorem covers every directed neighbour pair on the inherited disk domain,
for every positive source count. No mesh or mask enumeration is involved.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Labels

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Fib

theorem fixedPart_lt217 (c w : Nat) (hc : c < 3) (hw : w ∈ ST.fixedPart c) :
    w < 217 := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;>
    simp [ST.fixedPart, ST.E0, ST.E1, ST.E2] at hw <;> omega

/-- Root neighbours below ten are the source ports and the corrected rim pairs. -/
theorem star_pair_root_small (N c w : Nat) (hN : 1 ≤ N) (hc : c < 3)
    (hw : w ∈ ST.nbR N c) (hw10 : w < 10) : StarPair N (ST.lfR N) c w := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
  · have hcases : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 9 := by
      simp [ST.nbR, ST.E0, ST.mem_srcDown] at hw
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact root_port_01 N
    · exact (root_port_20 N hN).symm
    · exact root_tab_pair N 0 3 0 139 (by decide) (by decide) (by decide)
    · exact root_tab_pair N 0 4 140 1 (by decide) (by decide) (by decide)
    · exact root_tab_pair N 0 9 137 286 (by decide) (by decide) (by decide)
  · have hcases : w = 0 ∨ w = 2 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by
      simp [ST.nbR, ST.E1, ST.mem_srcUp] at hw
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact (root_port_01 N).symm
    · exact root_port_12 N hN
    · exact root_tab_pair N 1 4 145 140 (by decide) (by decide) (by decide)
    · exact root_tab_pair N 1 5 141 144 (by decide) (by decide) (by decide)
    · exact root_tab_pair N 1 6 281 143 (by decide) (by decide) (by decide)
  · have hcases : w = 0 ∨ w = 1 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 := by
      simp [ST.nbR, ST.E2] at hw
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact root_port_20 N hN
    · exact (root_port_12 N hN).symm
    · exact root_tab_pair N 2 6 283 281 (by decide) (by decide) (by decide)
    · exact root_tab_pair N 2 7 282 285 (by decide) (by decide) (by decide)
    · exact root_tab_pair N 2 8 295 282 (by decide) (by decide) (by decide)
    · exact root_tab_pair N 2 9 286 288 (by decide) (by decide) (by decide)

/-- Every neighbour of every root has the corrected two incident full faces. -/
theorem star_pair_root (N c : Nat) (hN : 1 ≤ N) (hc : c < 3)
    (w : Nat) (hw : w ∈ ST.nbR N c) : StarPair N (ST.lfR N) c w := by
  by_cases hw10 : w < 10
  · exact star_pair_root_small N c w hN hc hw hw10
  have hdc : ST.Dom N c := Or.inl hc
  have hcw : w ∈ ST.nbAll N c := by
    simpa only [ST.nbAll, ite_eq_left hc] using hw
  rcases ST.nbR_cases N c w hN hc hw with ⟨hr, _⟩ | ⟨hs1, hs2, _⟩ | ⟨_, _, hf⟩
  · omega
  · have hdw : ST.Dom N w := Or.inr (Or.inl ⟨hs1, hs2⟩)
    have hback := ST.disk_sym N c w hN hdc hdw hcw
    have hback' : c ∈ DS.nbS N w := by
      simpa only [ST.nbAll, ite_eq_right (show ¬ w < 3 by omega), ite_eq_left hs1] using hback
    obtain ⟨i, rfl⟩ : ∃ i, w = 285+i := ⟨w-285, by omega⟩
    exact (star_pair_source_corrected N i (by omega) c hback').symm
  · have hw217 := fixedPart_lt217 c w hc hf
    have hdw : ST.Dom N w := Or.inr (Or.inr ⟨by omega, hw217⟩)
    have hback := ST.disk_sym N c w hN hdc hdw hcw
    have hback' : c ∈ DF.nbF w := by
      simpa only [ST.nbAll, ite_eq_right (show ¬ w < 3 by omega),
        ite_eq_right (show ¬ 285 ≤ w by omega)] using hback
    exact (star_pair_fixed N w (by omega) hw217 c hback').symm

/-- Every directed disk-star pair has two distinct, bounded incident full faces. -/
theorem star_pair_all (N z : Nat) (hN : 1 ≤ N) (hz : ST.Dom N z)
    (w : Nat) (hw : w ∈ ST.nbAll N z) : StarPair N (ST.lfR N) z w := by
  rcases hz with hr | ⟨hs1, hs2⟩ | ⟨hf1, hf2⟩
  · have hw' : w ∈ ST.nbR N z := by simpa only [ST.nbAll, ite_eq_left hr] using hw
    exact star_pair_root N z hN hr w hw'
  · have hw' : w ∈ DS.nbS N z := by
      simpa only [ST.nbAll, ite_eq_right (show ¬ z < 3 by omega), ite_eq_left hs1] using hw
    obtain ⟨i, rfl⟩ : ∃ i, z = 285+i := ⟨z-285, by omega⟩
    exact star_pair_source_corrected N i (by omega) w hw'
  · have hw' : w ∈ DF.nbF z := by
      simpa only [ST.nbAll, ite_eq_right (show ¬ z < 3 by omega),
        ite_eq_right (show ¬ 285 ≤ z by omega)] using hw
    exact star_pair_fixed N z hf1 hf2 w hw'

end ConvexUnfolding.SectionJ.Labels

#print axioms ConvexUnfolding.SectionJ.Labels.star_pair_root_small
#print axioms ConvexUnfolding.SectionJ.Labels.star_pair_root
#print axioms ConvexUnfolding.SectionJ.Labels.star_pair_all
