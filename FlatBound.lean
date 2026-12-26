import Blooming.Compose
import Blooming.Solid

namespace NetSpace.Atlas
open Bloom Spatial
noncomputable section
variable {n : Nat} (d : Solid n)

theorem hit (p v : V) (u : d.contains p) (e : ∃ i, 0 < dot (d.plane i) v) :
    ∃ t : ℝ, ∃ i, d.onFace i (p+t • v) := by
  classical
  let I := Finset.univ.filter fun i => 0 < dot (d.plane i) v
  have mem (i) : i ∈ I ↔ 0 < dot (d.plane i) v := by simp [I]
  let r (i) := (d.offset i - dot (d.plane i) p) / dot (d.plane i) v
  obtain ⟨i,hi,lt⟩ := Finset.exists_min_image I r (by
    obtain ⟨i,k⟩ := e
    exact ⟨i,(mem i).mpr k⟩)
  have pos := (mem i).mp hi
  refine ⟨r i, i, fun j => ?_,?_⟩
  · rw [dot_plus,dot_right]
    by_cases h : 0 < dot (d.plane j) v
    · exact add_le_of_le_sub_left (by
        have w := (le_div_iff₀ h).mp (lt j ((mem j).mpr h))
        linarith)
    · have hn : 0 ≤ r i := div_nonneg (sub_nonneg.mpr (u i)) pos.le
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hn (le_of_not_gt h))).trans (u j)
  · rw [dot_plus,dot_right]
    simp only [r,div_mul_cancel₀ _ pos.ne']
    ring

theorem line (p v : V) (u : d.contains p)
    (h : ∃ M, ∀ f p, d.onFace f p → Spatial.sq p ≤ M) (w : ∃ x, d.onFace 0 x)
    (hv : Spatial.sq v = 1) : ∃ t : ℝ, ∃ i, d.onFace i (p+t • v) := by
  by_cases e : ∃ i, 0 < dot (d.plane i) v
  · exact hit d p v u e
  by_cases b : ∃ i, 0 < dot (d.plane i) (-v)
  · obtain ⟨t,i,k⟩ := hit d p (-v) u b
    exact ⟨-t,i,by simpa using k⟩
  have z (i) : dot (d.plane i) v = 0 := by
    have k := le_of_not_gt (fun t => b ⟨i,t⟩)
    have a := le_of_not_gt (fun t => e ⟨i,t⟩)
    rw [show dot (d.plane i) (-v) = -dot (d.plane i) v by simp [dot];ring] at k
    linarith
  obtain ⟨M,m⟩ := h
  obtain ⟨x,xh⟩ := w
  have all (t : ℝ) : Spatial.sq (x+t • v) ≤ M := by
    apply m 0
    exact ⟨fun i => by simpa only [dot_plus,dot_right,z,mul_zero,add_zero] using xh.1 i,
      by simpa only [dot_plus,dot_right,z,mul_zero,add_zero] using xh.2⟩
  have eq (t : ℝ) : Spatial.sq (x+t • v)+Spatial.sq (x+(-t) • v) = 2*Spatial.sq x + 2*t^2*Spatial.sq v := by
    simp [Spatial.sq,dot]; ring
  have a := eq (M+1)
  rw [hv] at a
  exfalso
  nlinarith [all (M+1),all (-(M+1)),Spatial.nonneg x,sq_nonneg M,sq_nonneg (M+1)]

theorem bound (h : ∃ M, ∀ f p, d.onFace f p → Spatial.sq p ≤ M) (v : ∃ x, d.onFace 0 x) :
    ∃ M, ∀ p, d.contains p → Spatial.sq p ≤ M := by
  obtain ⟨M,k⟩ := h
  refine ⟨2*M, fun p u => ?_⟩
  obtain ⟨a,f,hf⟩ := line d p (1,0,0) u ⟨M,k⟩ v (by norm_num [Spatial.sq,dot])
  obtain ⟨b,g,hg⟩ := line d p (0,1,0) u ⟨M,k⟩ v (by norm_num [Spatial.sq,dot])
  have s := k f _ hf
  have t := k g _ hg
  simp [Spatial.sq,dot] at s t ⊢
  nlinarith [sq_nonneg (p.1+a),sq_nonneg (p.2.1+b),sq_nonneg p.2.2]

end
end NetSpace.Atlas
