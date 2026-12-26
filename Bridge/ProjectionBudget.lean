import Bridge.ProjectionIdentity

namespace Bridge.Correct
open ConvexUnfolding RationalArea SpatialDevelopmentCertificate
open BinaryTarget SectionI Val SectionC DyadicBounds CircuitBounds
open SingleCut Padded Chain Chain.Patch Lean.Grind GuardErrors
open SourceReferenceGradients SourceCurvatureCycle
set_option maxHeartbeats 650000
noncomputable section
variable {b c w : Q3} {s r d : Rat}

structure Thin (s : Rat) (v : Q3) : Prop where
  x : Bounded v.x 2
  y : Bounded v.y 2
  z : Bounded v.z (2*s)

theorem thin_zero (p : 0 < s) : Thin s origin := by
  exact ⟨bounded_zero _ (by decide), bounded_zero _ (by decide),bounded_zero _ (by grind only)⟩

private theorem unit_bound {x : Rat} (h : x*x ≤ 1) : Bounded x 1 := by
  have u := rational_square_nonneg (x-1)
  have v := rational_square_nonneg (x+1)
  unfold Bounded
  grind

theorem normal_bound (cert : AreaCertificate ⟨origin,b,c⟩ r) :
    VBounded (rationalNormal b c r) 1 := by
  have eq := rationalNormal_unit _ _ _ cert.1 (parent_norm cert)
  generalize rationalNormal b c r = v at *
  have hx := rational_square_nonneg v.x
  have hy := rational_square_nonneg v.y
  have hz := rational_square_nonneg v.z
  unfold sq3 dot3 at eq
  exact ⟨unit_bound (by grind),unit_bound (by grind),unit_bound (by grind)⟩

private theorem sides {v u : Q3} (a : Thin s v) (b : Thin s u) :
    Bounded (sub3 v u).x 4 ∧ Bounded (sub3 v u).y 4 ∧ Bounded (sub3 v u).z (4*s) := by
  have ex := bounded_sub _ _ _ _ a.x b.x
  have ey := bounded_sub _ _ _ _ a.y b.y
  have ez := bounded_sub _ _ _ _ a.z b.z
  rw [show 2*s+2*s = 4*s by grind only] at ez
  rw [show (2:Rat)+2 = 4 by grind only] at ex ey
  exact ⟨ex,ey,ez⟩

private theorem edge_bound {v u : Q3} (a : Thin s v) (b : Thin s u) (hi : s ≤ 1) :
    sq3 (sub3 v u) ≤ 48 := by
  have ⟨x,y,z⟩ := sides a b
  have z' := bounded_mono _ _ 4 z (by grind only)
  have l := (bounded_mul _ _ _ _ x x).2
  have m := (bounded_mul _ _ _ _ y y).2
  have n := (bounded_mul _ _ _ _ z' z').2
  unfold sq3 dot3
  grind only

private theorem lateral {v u n : Q3} (a : Thin s v) (b : Thin s u) (t : Thin s w)
    (hn : VBounded n 1) :
    let q := cross3 (sub3 v w) (sub3 u w)
    n.z*q.z - 64*s ≤ dot3 q n := by
  have ⟨x,y,z⟩ := sides a t
  have ⟨l,m,j⟩ := sides b t
  have e := bounded_sub _ _ _ _ (bounded_mul _ _ _ _ y j) (bounded_mul _ _ _ _ z m)
  have f := bounded_sub _ _ _ _ (bounded_mul _ _ _ _ z l) (bounded_mul _ _ _ _ x j)
  have g := (bounded_mul _ _ _ _ e hn.1).1
  have h := (bounded_mul _ _ _ _ f hn.2.1).1
  simp only [cross3,dot3]
  grind only

structure Margins (b c w : Q3) (r s d : Rat) : Prop where
  scale : 0 < s
  small : s ≤ 1
  gap : 0 < d
  tiny : 65536*s ≤ d*d
  first : Thin s b
  second : Thin s c
  third : Thin s w
  area : 0 < r
  cert : AreaCertificate ⟨origin,b,c⟩ r
  upward : 1/4 ≤ (rationalNormal b c r).z
  height : 0 < (target b c w r).height ∧ (target b c w r).height ≤ 4*s
  planar : ∀ i, d*d/16 ≤ (shadow b c w i).z

namespace Margins
variable (m : Margins b c w r s d)
include m

theorem ends (i : Fin 3) :
    let q := Apex.cyclic ⟨origin,b,c⟩ i
    Thin s q.a ∧ Thin s q.b := by
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl|rfl
  · exact ⟨m.first,m.second⟩
  · exact ⟨m.second,thin_zero m.scale⟩
  · exact ⟨thin_zero m.scale,m.first⟩

theorem chord (i : Fin 3) : (target b c w r).e i ≤ 48 :=
  edge_bound (m.ends i).2 (m.ends i).1 m.small

theorem lower (i : Fin 3) : d*d/128 ≤ r * (target b c w r).weight i := by
  rw [target_weight,Rat.mul_comm r,Rat.div_mul_cancel m.cert.1]
  have side : (rationalNormal b c r).z * (shadow b c w i).z - 64*s ≤
      dot3 (shadow b c w i) (rationalNormal b c r) :=
    lateral (m.ends i).1 (m.ends i).2 m.third (normal_bound m.cert)
  have l := m.planar i
  have p := m.scale
  have t := m.tiny
  have bound := Rat.mul_le_mul_of_nonneg_right m.upward (show 0 ≤ (shadow b c w i).z by grind only)
  grind only

theorem ready : (target b c w r).Ready := by
  refine ⟨m.area,m.cert,m.height.1,?_,target_sum m.cert w⟩
  intro i
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt m.area)
  have t := m.tiny
  have p := m.scale
  have lo := m.lower i
  grind only

end Margins
end
end Bridge.Correct
