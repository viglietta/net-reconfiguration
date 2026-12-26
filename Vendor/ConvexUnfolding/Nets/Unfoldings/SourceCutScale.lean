module

public import ConvexUnfolding.Nets.Fibers.CutBadBlock
public import ConvexUnfolding.Nets.Unfoldings.SourceTreeField
public import ConvexUnfolding.Nets.TheoremT.SourceSpokeReserve

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Explicit dyadic scales for the source bad-block witness
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development.SourceCut
open Lean.Grind Std ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SectionC.SourcePlacement ConvexUnfolding.SectionC.CircuitBounds
  ConvexUnfolding.SectionI.Fib

def areaFloor (N T L : Nat) : Rat := 1/(power (150+L)*(N:Rat)*(T:Rat))
def lambda (N T L : Nat) : Rat := 1/(power (900+L)*(N:Rat)*((T:Rat)*(T:Rat)))
def sideFloor (N T L : Nat) : Rat :=
  1/(power (1200+2*L)*((N:Rat)*(N:Rat))*((T:Rat)*(T:Rat)*(T:Rat)))

theorem natRat_one_le (n : Nat) (h : 0<n) : (1:Rat)≤n := by
  have hh := Rat.natCast_le_natCast.mpr (show 1≤n by omega)
  simpa only [Rat.natCast_ofNat] using hh

theorem zOf_le_one (N T L : Nat) (hN : 0<N) (hT : 0<T) : Place.zOf N T L≤1 := by
  have hn := natRat_one_le N hN
  have ht := natRat_one_le T hT
  have hp := power_one_le L
  have hnt : (1:Rat)≤(N:Rat)*(T:Rat) := by
    have hh := Rat.mul_le_mul_of_nonneg_left ht (show (0:Rat)≤N by grind)
    grind
  have hd : (1:Rat)≤power L*(N:Rat)*(T:Rat) := by
    have hh := Rat.mul_le_mul_of_nonneg_right hp (show (0:Rat)≤(N:Rat)*(T:Rat) by grind)
    grind
  have hb := (positive_inverse_bound (power L*(N:Rat)*(T:Rat)) 1 (by decide) hd).2
  simpa only [Place.zOf,power,show (1:Rat)/1=1 by decide +kernel] using hb

theorem areaFloor_eq (N T L : Nat) : areaFloor N T L=(1/power 150)*Place.zOf N T L := by
  unfold areaFloor Place.zOf
  rw [power_add]
  change 1/(power 150*power L*(N:Rat)*(T:Rat))=(1/power 150)*(1/(power L*(N:Rat)*(T:Rat)))
  simp only [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev]
  grind

theorem areaFloor_bounds (N T L : Nat) (hN : 0<N) (hT : 0<T) :
    0<areaFloor N T L ∧ areaFloor N T L≤1/power 150 := by
  rw [areaFloor_eq]
  have ha : (0:Rat)<1/power 150 := Scores.div_pos' (by decide) (power_pos _)
  have hz := Place.zOf_pos N T L hN hT
  have hb := Rat.mul_le_mul_of_nonneg_left (zOf_le_one N T L hN hT) (Rat.le_of_lt ha)
  exact ⟨Rat.mul_pos ha hz,by simpa only [Rat.mul_one] using hb⟩

theorem lambda_bounds (N T L : Nat) (hN : 0<N) (hT : 0<T) :
    0<lambda N T L ∧ lambda N T L<1/2 := by
  have hn := natRat_one_le N hN
  have ht := natRat_one_le T hT
  have hp : (4:Rat)≤power (900+L) := by
    have hh := power_mono 2 (900+L) (by omega)
    exact hh
  have htt : (1:Rat)≤(T:Rat)*(T:Rat) := by
    have hh := Rat.mul_le_mul_of_nonneg_left ht (show (0:Rat)≤T by grind)
    grind
  have hntt : (1:Rat)≤(N:Rat)*((T:Rat)*(T:Rat)) := by
    have hh := Rat.mul_le_mul_of_nonneg_left htt (show (0:Rat)≤N by grind)
    grind
  have hd : (4:Rat)≤power (900+L)*(N:Rat)*((T:Rat)*(T:Rat)) := by
    have hh := Rat.mul_le_mul_of_nonneg_left hntt (Rat.le_of_lt (power_pos (900+L)))
    grind
  have hb := (positive_inverse_bound (power (900+L)*(N:Rat)*((T:Rat)*(T:Rat))) 4 (by decide) hd).2
  refine ⟨Scores.div_pos' (by decide) (by grind),?_⟩
  change lambda N T L≤1/4 at hb
  grind

theorem lambda_times_power (N T L : Nat) (hN : 0<N) (hT : 0<T) :
    lambda N T L*power 37=CB.muB N T L := by
  rw [CB.muB_eq N T L hN hT]
  have he : power (900+L)=power 37*(power 863*power L) := by
    rw [←power_add,←power_add]
    congr 1
    omega
  unfold lambda
  rw [he]
  change 1/(power 37*(power 863*power L)*(N:Rat)*((T:Rat)*(T:Rat)))*power 37=
    1/(power 863*(power L*((N:Rat)*((T:Rat)*(T:Rat)))))
  simp only [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev]
  have hc := Rat.inv_mul_cancel (power 37) (Rat.ne_of_gt (power_pos 37))
  grind

theorem lambda_budget (N T L : Nat) (hN : 0<N) (hT : 0<T) :
    lambda N T L*(1536*1)≤CB.muB N T L := by
  have hc : (1536:Rat)≤power 37 := by decide +kernel
  have hh := Rat.mul_le_mul_of_nonneg_left hc (Rat.le_of_lt (lambda_bounds N T L hN hT).1)
  rw [lambda_times_power N T L hN hT] at hh
  simpa only [Rat.mul_one] using hh

theorem lambda_area (N T L : Nat) :
    lambda N T L*areaFloor N T L=
      1/(power (1050+2*L)*((N:Rat)*(N:Rat))*((T:Rat)*(T:Rat)*(T:Rat))) := by
  have he : power (1050+2*L)=power (900+L)*power (150+L) := by
    rw [←power_add]
    congr 1
    omega
  unfold lambda areaFloor
  rw [he]
  simp only [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev]
  grind

theorem sideFloor_lt_lambda_area (N T L : Nat) (hN : 0<N) (hT : 0<T) :
    sideFloor N T L<lambda N T L*areaFloor N T L := by
  rw [lambda_area]
  unfold sideFloor
  have hn : (0:Rat)<N := Rat.natCast_pos.mpr hN
  have ht : (0:Rat)<T := Rat.natCast_pos.mpr hT
  have hd : (0:Rat)<((N:Rat)*(N:Rat))*((T:Rat)*(T:Rat)*(T:Rat)) :=
    Rat.mul_pos (Rat.mul_pos hn hn) (Rat.mul_pos (Rat.mul_pos ht ht) ht)
  apply FwdN.one_div_lt
  · have hh := Rat.mul_pos (power_pos (1050+2*L)) hd
    simpa only [Rat.mul_assoc] using hh
  · have hh := Rat.mul_lt_mul_of_pos_right
      (FwdN.power_lt (1050+2*L) (1200+2*L) (by omega)) hd
    simpa only [Rat.mul_assoc] using hh

#print axioms lambda_bounds
#print axioms lambda_budget
#print axioms sideFloor_lt_lambda_area
end ConvexUnfolding.SectionJ.Development.SourceCut
