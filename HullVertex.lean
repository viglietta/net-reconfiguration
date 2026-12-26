import HullBound

namespace NetSpace.Triangle.Input

open ConvexUnfolding BinaryTarget RationalArea
open HullVertices HullFacetUniqueness HullEdgeIncidence TriangleEdges
open Bloom Spatial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
variable (x : Input)

variable {x} {d : Solid x.n} {p q : V}

def preserves {n : Nat} (d : Solid n) (p q : V) := ∀ f, d.onFace f p → d.onFace f q

theorem vertex_test {n : Nat} (D : Solid n) (hp : D.contains p) :
    D.vertex p ↔ ∀ q, D.contains q → preserves D p q → p = q := by
  constructor
  · intro vert q hq all
    let limit (f : Fin (n+1)) := if dot (D.plane f) p < D.offset f then
      gap (D.plane f) (D.offset f) p / (gap (D.plane f) (D.offset f) q + 1) else 1
    have gt (f : Fin (n+1)) : 0 < limit f := by
      have z : 0 ≤ gap (D.plane f) (D.offset f) q := sub_nonneg.mpr (hq f)
      unfold limit
      split
      · rename_i l
        exact div_pos (sub_pos.mpr l) (by linarith)
      · exact zero_lt_one
    obtain ⟨i,_,small⟩ := Finset.exists_min_image Finset.univ limit Finset.univ_nonempty
    let t := min (limit i) 1
    have pos : 0 < t := lt_min (gt i) zero_lt_one
    have m : t ≤ 1 := min_le_right _ _
    have lo (f : Fin (n+1)) :
        t * gap (D.plane f) (D.offset f) q ≤ gap (D.plane f) (D.offset f) p := by
      by_cases b : dot (D.plane f) p < D.offset f
      · have z : 0 ≤ gap (D.plane f) (D.offset f) q := sub_nonneg.mpr (hq f)
        have h : t ≤ limit f := (min_le_left _ _).trans (small f (Finset.mem_univ _))
        unfold limit at h
        rw [ite_eq_left b] at h
        have l := (le_div_iff₀ (by linarith : 0 < gap (D.plane f) (D.offset f) q + 1)).mp h
        linarith
      · have e := (hp f).eq_or_lt.resolve_right b
        have l := (all f ⟨hp,e⟩).2
        simp [gap,l,e]
    let u := p + t • (p-q)
    let v := p - t • (p-q)
    have minus (f : Fin (n+1)) : dot (D.plane f) u ≤ D.offset f := by
      have b := lo f
      have z := mul_nonneg pos.le (sub_nonneg.mpr (hp f))
      simp only [gap] at b
      simp [u,dot] at b z ⊢
      linarith
    have plus (f : Fin (n+1)) : dot (D.plane f) v ≤ D.offset f := by
      have b := mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr (hp f))
      have z := mul_nonneg pos.le (sub_nonneg.mpr (hq f))
      simp [v,dot] at b z ⊢
      linarith
    have e := vert.2 u v minus plus (by dsimp [u,v]; abel)
    have e' : (t+t) • (p-q) = 0 := by
      rw [add_smul]
      have j := sub_eq_zero.mpr e
      dsimp [u,v] at j
      calc
        _ = p+t • (p-q) - (p-t • (p-q)) := by abel
        _ = 0 := j
    exact sub_eq_zero.mp ((smul_eq_zero.mp e').resolve_left (add_pos pos pos).ne')
  · intro test
    refine ⟨hp,?_⟩
    intro y z hy hz e
    have hit (f) (a : D.onFace f p) :
        D.onFace f y ∧ D.onFace f z := by
      have k : dot (D.plane f) y + dot (D.plane f) z = D.offset f + D.offset f := by
        rw [← dot_plus,e,dot_plus,a.2]
      exact ⟨⟨hy,by linarith [hy f,hz f]⟩,⟨hz,by linarith [hy f,hz f]⟩⟩
    exact (test y hy (fun f a => (hit f a).1)).symm.trans (test z hz (fun f a => (hit f a).2))

namespace Forms
variable (h : x.Forms d.plane d.offset)
include h

theorem vertex_inside {i : Nat} (hi : i < x.verts.length) : d.contains (x.vtx i) :=
  fun f => (h.supports f hi).1

theorem vertex_on {i : Nat} (hi : i < x.verts.length) (f : x.Face) :
    d.onFace f (x.vtx i) ↔ x.atCorner f i :=
  (and_iff_right (h.vertex_inside hi)).trans (h.supports f hi).2

theorem at_corner {i : Nat} {f : x.Face} (a : x.atCorner f i) :
    d.onFace f (x.vtx i) := (h.vertex_on (x.corner_index a) f).mpr a

theorem active_gap {f : x.Face} {a b c : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b) (pc : 0 ≤ c)
    (s : a+b+c=1) (g : x.Face) (e : d.onFace g (x.bary f a b c)) :
      (a * gap (d.plane g) (d.offset g) (x.vtx (x.fa f)) = 0) ∧
      (b * gap (d.plane g) (d.offset g) (x.vtx (x.fb f)) = 0) ∧
      (c * gap (d.plane g) (d.offset g) (x.vtx (x.fc f)) = 0) := by
    have z : gap (d.plane g) (d.offset g) (x.bary f a b c) = 0 := sub_eq_zero.mpr e.2.symm
    rw [x.bary_gap f _ _ s] at z
    have u := mul_nonneg pa (h.nonneg g (x.qa f))
    have v := mul_nonneg pb (h.nonneg g (x.qb f))
    have w := mul_nonneg pc (h.nonneg g (x.qc f))
    exact ⟨by linarith,by linarith,by linarith⟩
theorem active_corner {f : x.Face} {p : V} (active : d.onFace f p) :
    ∃ i, x.atCorner f i ∧ preserves d p (x.vtx i) := by
  obtain ⟨a,b,c,pa,pb,pc,s,rfl⟩ := (h.closed f p).mp active
  have hit := h.active_gap (f:=f) pa pb pc s
  by_cases u : a = 0
  · by_cases v : b = 0
    · have w : c ≠ 0 := by linarith
      exact ⟨_,x.qc f,fun g e => ⟨h.vertex_inside (x.corner_index (x.qc f)),
        (sub_eq_zero.mp ((mul_eq_zero.mp (hit g e).2.2).resolve_left w)).symm⟩⟩
    · exact ⟨_,x.qb f,fun g e => ⟨h.vertex_inside (x.corner_index (x.qb f)),
        (sub_eq_zero.mp ((mul_eq_zero.mp (hit g e).2.1).resolve_left v)).symm⟩⟩
  · exact ⟨_,x.qa f,fun g e => ⟨h.vertex_inside (x.corner_index (x.qa f)),
      (sub_eq_zero.mp ((mul_eq_zero.mp (hit g e).1).resolve_left u)).symm⟩⟩

theorem has_label {p : V} (hp : d.vertex p) :
    ∃ i, i < x.verts.length ∧ p = x.vtx i := by
  by_cases e : ∃ f, d.onFace f p
  · obtain ⟨f,hf⟩ := e
    obtain ⟨i,hi,all⟩ := h.active_corner hf
    exact ⟨i,x.corner_index hi,(vertex_test d hp.1).mp hp _ (h.at_corner hi).1 all⟩
  · have k : 0 < x.verts.length := by have := x.verts_ok.1;omega
    exact ⟨0,k,(vertex_test d hp.1).mp hp _ (h.vertex_inside k)
      (fun g t => (e ⟨g,t⟩).elim)⟩
end Forms

end
end NetSpace.Triangle.Input
