module

public import ConvexUnfolding.Nets.Tables.CanonicalSlotMeaning

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Nine cap slots reconstruct the actual preliminary strain

The four box parameters have disjoint support on each face. Consequently the
constant, four linear terms and four squares reconstruct capS exactly.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

theorem sumPoint_congr (f g : Nat → Q2) :
    ∀ n, (∀ s, s<n → f s=g s) → sumPoint n f=sumPoint n g
  | 0,_ => rfl
  | n+1,h => by
    simp only [sumPoint]
    rw [sumPoint_congr f g n (fun s hs => h s (by omega)),h n (by omega)]

def slotWeight (t : Nat → Rat) (s : Nat) : Rat :=
  if s=0 then 1 else if s≤4 then t (s-1) else t (s-5)*t (s-5)

def gradientSlot (g0 : Q2) (g : Nat → Q2) (s : Nat) (p : Q2) : Q2 :=
  if s=0 then strain g0 p
  else if s≤4 then
    scale2 (1/2) (add2 (scale2 (dot2 g0 p) (g (s-1)))
      (scale2 (dot2 (g (s-1)) p) g0))
  else strain (g (s-5)) p

theorem gradient_zero (P : Nat → Q2) (f : Tri) :
    gradient P (fun _ => 0) f=(0,0) := by
  simp only [gradient,sub2,det2,Rat.sub_self,Rat.zero_mul,Rat.mul_zero,
    Rat.div_def]

theorem baseSlope_capG_zero (P : Nat → Q2) (N : Nat) (e : List Bool)
    (q : Nat) (hq : q<1797) (j : Nat) (hj : j<4)
    (hne : j≠faceHeightParameter (F0 q)) :
    capG P (baseSlope N j) N (layoutOf P N e) q=(0,0) := by
  unfold capG
  rw [gradient_eq_of_corners (lP P N (layoutOf P N e))
    (lH (baseSlope N j) N (layoutOf P N e)) (fun _ => 0)
    (lface (layoutOf P N e) q) ?_]
  · exact gradient_zero _ _
  · intro k
    have hs := fixed_face_support q hq (Labels.labelAt (F0 q) k)
      (TheoremT.labelAt_mem (F0 q) k)
    have hz := recordSupport_zero _ _ (fixed_vertex_support _ hs.1) j hj
      (by rcases hs.2 with h|h <;> omega)
    unfold lH baseSlope
    rw [table_corner_unshift P N e q hq k,hz]
    change (0:Rat)/_=0
    simp only [Rat.div_def,Rat.zero_mul]

theorem base_capG_exact (P : Nat → Q2) (N : Nat) (e : List Bool)
    (q : Nat) (hq : q<1797) (t : Nat → Rat) :
    capG P (baseHeight N t) N (layoutOf P N e) q=
      add2 (capG P (baseConstant N) N (layoutOf P N e) q)
        (scale2 (t (faceHeightParameter (F0 q)))
          (capG P (baseSlope N (faceHeightParameter (F0 q))) N (layoutOf P N e) q)) := by
  unfold capG
  have he := gradient_eq_of_corners (lP P N (layoutOf P N e))
    (lH (baseHeight N t) N (layoutOf P N e))
    (fun v => lH (baseConstant N) N (layoutOf P N e) v+
      t (faceHeightParameter (F0 q))*
      lH (baseSlope N (faceHeightParameter (F0 q))) N (layoutOf P N e) v)
    (lface (layoutOf P N e) q) (baseHeight_face_corner P N e q hq t)
  exact he.trans (gradient_affine _ _ _ _ _)

theorem strain_single_slots (g0 : Q2) (g : Nat → Q2) (j : Nat) (hj : j<4)
    (hz : ∀ k, k<4 → k≠j → g k=(0,0)) (t : Nat → Rat) (p : Q2) :
    strain (add2 g0 (scale2 (t j) (g j))) p=
      sumPoint 9 (fun s => scale2 (slotWeight t s) (gradientSlot g0 g s p)) := by
  have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases hc with rfl|rfl|rfl|rfl
  · have h1 := hz 1 (by decide) (by decide)
    have h2 := hz 2 (by decide) (by decide)
    have h3 := hz 3 (by decide) (by decide)
    apply Prod.ext <;>
      simp [sumPoint,slotWeight,gradientSlot,h1,h2,h3,strain,scale2,add2,dot2] <;> grind
  · have h0 := hz 0 (by decide) (by decide)
    have h2 := hz 2 (by decide) (by decide)
    have h3 := hz 3 (by decide) (by decide)
    apply Prod.ext <;>
      simp [sumPoint,slotWeight,gradientSlot,h0,h2,h3,strain,scale2,add2,dot2] <;> grind
  · have h0 := hz 0 (by decide) (by decide)
    have h1 := hz 1 (by decide) (by decide)
    have h3 := hz 3 (by decide) (by decide)
    apply Prod.ext <;>
      simp [sumPoint,slotWeight,gradientSlot,h0,h1,h3,strain,scale2,add2,dot2] <;> grind
  · have h0 := hz 0 (by decide) (by decide)
    have h1 := hz 1 (by decide) (by decide)
    have h2 := hz 2 (by decide) (by decide)
    apply Prod.ext <;>
      simp [sumPoint,slotWeight,gradientSlot,h0,h1,h2,strain,scale2,add2,dot2] <;> grind

theorem base_capS_weighted_slots (P : Nat → Q2) (N : Nat) (e : List Bool)
    (q : Nat) (hq : q<1797) (t : Nat → Rat) (p : Q2) :
    capS P (baseHeight N t) N (layoutOf P N e) q p=
      sumPoint 9 (fun s => scale2 (slotWeight t s) (baseCapSlot P N e s q p)) := by
  change strain (capG P (baseHeight N t) N (layoutOf P N e) q) p=_
  rw [base_capG_exact P N e q hq t]
  exact strain_single_slots _ _ (faceHeightParameter (F0 q))
    (faceHeightParameter_lt _) (fun k hk hne => baseSlope_capG_zero P N e q hq k hk hne) t p

theorem canonical_capS_weighted_slots (q : Nat) (hq : q<1797) (t : Nat → Rat) (p : Q2) :
    capS CanB.footP (baseHeight 1 t) 1 (layoutOf CanB.footP 1 CanB.e0) q p=
      sumPoint 9 (fun s => scale2 (slotWeight t s) (canonicalCapSlot s q p)) := by
  rw [base_capS_weighted_slots CanB.footP 1 CanB.e0 q hq t p]
  apply sumPoint_congr
  intro s _
  rw [canonicalCapSlot_actual s q hq p]

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.base_capS_weighted_slots
#print axioms ConvexUnfolding.SectionJ.Registered.canonical_capS_weighted_slots
