module

public import ConvexUnfolding.Nets.Tables.CanonicalSlotKernel
public import ConvexUnfolding.Nets.Tables.SlotLinear

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Canonical slot gradients denote the actual layout gradients

The literal triangle coordinates and original height labels are related to the
existing canonical layout. This bridge does not evaluate a propagated field.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

theorem triList_map_getD (P : Nat → Q2) (f : Tri) (k : Fin 3) :
    ((triList f).map P).getD k.val (0,0)=P (Labels.labelAt f k) := by
  rcases Fib.CP.fin3 k with rfl|rfl|rfl <;> rfl

theorem canonicalPoint_actual (q : Nat) (k : Fin 3) :
    canonicalPoint q k.val=
      lP CanB.footP 1 (layoutOf CanB.footP 1 CanB.e0)
        (Labels.labelAt (lface (layoutOf CanB.footP 1 CanB.e0) q) k) := by
  unfold canonicalPoint
  rw [← Canonical.actual_triangles]
  exact triList_map_getD _ _ k

theorem gradient_congr_corners (P Q : Nat → Q2) (H K : Nat → Rat) (f g : Tri)
    (hp : ∀ k : Fin 3, P (Labels.labelAt f k)=Q (Labels.labelAt g k))
    (hh : ∀ k : Fin 3, H (Labels.labelAt f k)=K (Labels.labelAt g k)) :
    gradient P H f=gradient Q K g := by
  have hp0 := hp 0
  have hp1 := hp 1
  have hp2 := hp 2
  have hh0 := hh 0
  have hh1 := hh 1
  have hh2 := hh 2
  change P f.1=Q g.1 at hp0
  change P f.2.1=Q g.2.1 at hp1
  change P f.2.2=Q g.2.2 at hp2
  change H f.1=K g.1 at hh0
  change H f.2.1=K g.2.1 at hh1
  change H f.2.2=K g.2.2 at hh2
  unfold gradient
  rw [hp0,hp1,hp2,hh0,hh1,hh2]

def canonicalHeight (H : Nat → Rat) (v : Nat) : Rat :=
  H (Con.RefSem.unshift 1 v)

theorem canonicalGradient_actual (H : Nat → Rat) (q : Nat) (hq : q<1797) :
    canonicalGradient H q=
      capG CanB.footP (canonicalHeight H) 1 (layoutOf CanB.footP 1 CanB.e0) q := by
  unfold canonicalGradient capG
  apply gradient_congr_corners
  · intro k
    have hk : Labels.labelAt (0,1,2) k=k.val := by
      rcases Fib.CP.fin3 k with rfl|rfl|rfl <;> rfl
    rw [hk]
    exact canonicalPoint_actual q k
  · intro k
    have hk : Labels.labelAt (0,1,2) k=k.val := by
      rcases Fib.CP.fin3 k with rfl|rfl|rfl <;> rfl
    change H (corner (lk 64 CF (0,0,0) q) (Labels.labelAt (0,1,2) k))=
      H (Con.RefSem.unshift 1
        (lorig 1 (layoutOf CanB.footP 1 CanB.e0)
          (Labels.labelAt (lface (layoutOf CanB.footP 1 CanB.e0) q) k)))
    rw [hk,table_corner_unshift CanB.footP 1 CanB.e0 q hq k]
    rw [lkF]
    congr 1

theorem unshift_zero (v : Nat) : Con.RefSem.unshift 0 v=v := by
  simp only [Con.RefSem.unshift,Nat.sub_zero,ite_self]

theorem canonicalHeight_constant : canonicalHeight (baseConstant 0)=baseConstant 1 := by
  funext v
  unfold canonicalHeight baseConstant
  rw [unshift_zero]

theorem canonicalHeight_slope (j : Nat) : canonicalHeight (baseSlope 0 j)=baseSlope 1 j := by
  funext v
  unfold canonicalHeight baseSlope
  rw [unshift_zero]

theorem canonicalGradient_constant (q : Nat) (hq : q<1797) :
    canonicalGradient (baseConstant 0) q=
      capG CanB.footP (baseConstant 1) 1 (layoutOf CanB.footP 1 CanB.e0) q := by
  rw [canonicalGradient_actual _ q hq,canonicalHeight_constant]

theorem canonicalGradient_slope (j q : Nat) (hq : q<1797) :
    canonicalGradient (baseSlope 0 j) q=
      capG CanB.footP (baseSlope 1 j) 1 (layoutOf CanB.footP 1 CanB.e0) q := by
  rw [canonicalGradient_actual _ q hq,canonicalHeight_slope]

/-- The same nine cap slots, defined directly from the existing layout. -/
def baseCapSlot (P : Nat → Q2) (N : Nat) (e : List Bool) (s q : Nat) (p : Q2) : Q2 :=
  let L := layoutOf P N e
  if s=0 then strain (capG P (baseConstant N) N L q) p
  else if s≤4 then
    let g0 := capG P (baseConstant N) N L q
    let g1 := capG P (baseSlope N (s-1)) N L q
    scale2 (1/2) (add2 (scale2 (dot2 g0 p) g1) (scale2 (dot2 g1 p) g0))
  else strain (capG P (baseSlope N (s-5)) N L q) p

theorem canonicalCapSlot_actual (s q : Nat) (hq : q<1797) (p : Q2) :
    canonicalCapSlot s q p=baseCapSlot CanB.footP 1 CanB.e0 s q p := by
  unfold canonicalCapSlot baseCapSlot
  rw [canonicalGradient_constant q hq,
    canonicalGradient_slope (s-1) q hq,canonicalGradient_slope (s-5) q hq]

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.canonicalGradient_actual
#print axioms ConvexUnfolding.SectionJ.Registered.canonicalCapSlot_actual
