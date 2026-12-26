import Bridge.Obstruction
import ConvexUnfolding.Nets.Guards.H1Guard

namespace Bridge.Disk
open ConvexUnfolding ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.H1Cert ConvexUnfolding.MaskAdapter
open Bridge.Obstruction

private theorem label {N j a b : Nat}
    (e : Dual.IntEdge mem3 (· ∈ guardFaces N j) a b) :
    (min a b,max a b) ∈ fullLabels N := by
  obtain ⟨ne,f,_,hf,_,_,ha,hb,_⟩ := e
  apply (fullLabels_perm N).mem_iff.mpr
  apply List.mem_append.mpr
  apply Or.inl
  refine ((extEdges_spec N).2 _).mpr ⟨f,List.mem_of_mem_drop (List.mem_of_mem_take hf),?_⟩
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · rw [Nat.min_eq_left (Nat.le_of_lt lt),Nat.max_eq_right (Nat.le_of_lt lt)]
    exact hasEdge_of_corner f a b lt ha hb
  · rw [Nat.min_eq_right (Nat.le_of_lt lt),Nat.max_eq_left (Nat.le_of_lt lt)]
    exact hasEdge_of_corner f b a lt hb ha

private def selected (g : Nat → Nat) (kept : Nat → Nat → Prop) (e : Nat × Nat) : Prop :=
  ∃ x y, x < 71 ∧ y < 71 ∧ kept x y ∧ (min (g x) (g y), max (g x) (g y)) = e

open Classical in
private noncomputable def encode (L : List (Nat × Nat)) (p : Nat × Nat → Prop) : List Bool :=
  L.map fun e => decide (p e)

private theorem read_bit (L : List (Nat × Nat)) (p : Nat × Nat → Prop)
    (i : Nat) (hi : i < L.length) :
    (encode L p).getD i false = true ↔ p (L.getD i (0,0)) := by
  classical
  simp [encode,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

private theorem decode (N : Nat) (p : Nat × Nat → Prop) (a b : Nat)
    (he : (min a b,max a b) ∈ fullLabels N) :
    KeptM N (encode (fullLabels N) p) a b ↔ p (min a b,max a b) := by
  constructor
  · rintro ⟨i,hi,labelled,h⟩
    rw [← labelled]
    exact (read_bit _ _ i hi).mp h
  · intro h
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp he
    have hx : (fullLabels N).getD i (0,0) = (min a b,max a b) := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,eq]
    exact ⟨i,hi,hx,(read_bit _ _ i hi).mpr (hx.symm ▸ h)⟩

variable {M : Mesh} {b : Block} (c : Copy M b) (h : List Bool)

noncomputable def shadow (N j : Nat) :=
  encode (fullLabels N) (selected (guardLabel N j) (c.kept h))

theorem shadow_iff (N j : Nat) (hj : j < 13) {x y : Nat}
    (edge : Dual.IntEdge mem3 (· ∈ templateFaces) x y) :
    KeptM N (shadow c h N j) (guardLabel N j x) (guardLabel N j y) ↔ c.kept h x y := by
  obtain ⟨hx,hy⟩ := Dual.ie_lt template_good edge
  have img := (Dual.transfer_ie template_good (guard_relabel N j hj) hx hy).mpr edge
  unfold shadow
  rw [decode _ _ _ _ (label img)]
  constructor
  · rintro ⟨v,w,hv,hw,bit,eq⟩
    have pair : (guardLabel N j v = guardLabel N j x ∧ guardLabel N j w = guardLabel N j y) ∨
        (guardLabel N j v = guardLabel N j y ∧ guardLabel N j w = guardLabel N j x) := by
      simp only [Prod.mk.injEq] at eq
      omega
    rcases pair with ⟨vx,wy⟩ | ⟨vy,wx⟩
    · rw [← guardLabel_inj N j hj hv hx vx, ← guardLabel_inj N j hj hw hy wy]
      exact bit
    · rw [← guardLabel_inj N j hj hw hx wx, ← guardLabel_inj N j hj hv hy vy]
      exact c.sym h _ _ bit
  · exact fun bit => ⟨x,y,hx,hy,bit,rfl⟩

theorem shadow_cut (N j : Nat) (hj : j < 13) (par : Nat → Nat) (rec : Records c h par) :
    GuardCut N (shadow c h N j) j par := by
  intro x y hx hy
  rw [Dual.transfer_ie template_good (guard_relabel N j hj) hx hy,← rec x y,
      ← c.cut_iff h x y]
  exact and_congr_right fun e => not_congr (shadow_iff c h N j hj e)

end Bridge.Disk
