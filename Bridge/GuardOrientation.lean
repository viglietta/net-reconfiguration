import Bridge.FixedBody
import ConvexUnfolding.Nets.TheoremT.OrientationAlgebra

namespace Bridge.GuardOrientation
open ConvexUnfolding TriangleSemantics PlaneRigidity MaskAdapter
open RationalTreeDevelopment CanonicalTreeUnfolding
open SectionJ.Registered SectionJ.TheoremT.SourcePhase SectionJ.Development
open SectionI.H1Cert SectionC.DyadicBounds SectionC.CircuitBounds
open Disk DiskPairs

noncomputable section

def Aligned (i j : Nat) : Prop :=
  ∃ a b d e : Fin 3, a ≠ b ∧ d ≠ e ∧ slot i a = slot j d ∧ slot i b = slot j e ∧
    cornerSense a b ≠ cornerSense d e

theorem Aligned.symm {i j : Nat} (h : Aligned i j) : Aligned j i := by
  obtain ⟨a,b,d,e,ha,hd,ad,be,ne⟩ := h
  exact ⟨d,e,a,b,hd,ha,ad.symm,be.symm,Ne.symm ne⟩

private def loop : List (Fin 3 × Fin 3) := [(0,1),(1,2),(2,0)]

private def check (p : Nat × Nat) : Bool :=
  loop.any fun ab => loop.any fun ed =>
    decide (ab.1 ≠ ab.2 ∧ ed.2 ≠ ed.1 ∧ slot p.1 ab.1 = slot p.2 ed.2 ∧
      slot p.1 ab.2 = slot p.2 ed.1 ∧ cornerSense ab.1 ab.2 ≠ cornerSense ed.2 ed.1)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem checked : pairs.all check = true := by decide +kernel

private theorem aligned_pair {p : Nat × Nat} (hp : p ∈ pairs) : Aligned p.1 p.2 := by
  obtain ⟨ab,_,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked _ hp)
  obtain ⟨ed,_,ok⟩ := List.any_eq_true.mp h
  exact ⟨ab.1,ab.2,ed.2,ed.1,of_decide_eq_true ok⟩

theorem aligned {M : Mesh} {b : Block} {c : Obstruction.Copy M b} {h : List Bool}
    {i j : Nat} (link : Link c h i j) : Aligned i j := by
  obtain ⟨hi,hj,e,he,pair⟩ := link
  obtain ⟨f,g,hf,hg,ne,m,n,neq,fx,fy,gx,gy⟩ := c.row _ (List.mem_filter.mp he).1
  obtain ⟨p,hp,sideEq⟩ := List.mem_map.mp (complete hf hg ne neq fx fy gx gy)
  obtain ⟨ft,gu,diff,l,r,lt,tx,ty,ux,uy⟩ := row hp
  have eq : Hinge.Pair (tri p.1) (tri p.2) f g := by
    rcases FlagEdges.pair_iff.mpr ((FlagEdges.sorted_eq lt).trans sideEq) with
      ⟨a,b⟩|⟨a,b⟩
    · simp only [a,b] at tx ty ux uy
      exact identify hf hg ft gu ne diff neq fx fy gx gy tx ty ux uy
    · simp only [a,b] at tx ty ux uy
      exact identify hf hg ft gu ne diff neq fx fy gx gy ty tx uy ux
  have axis : Aligned (templateFaces.idxOf f) (templateFaces.idxOf g) := by
    rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [l,r]
    · exact aligned_pair hp
    · exact (aligned_pair hp).symm
  have li : templateFaces.idxOf (LocalView.guardFace i) = i := (pick hi).2
  have lj : templateFaces.idxOf (LocalView.guardFace j) = j := (pick hj).2
  rw [←m,←n] at pair
  rcases pair with ⟨s,t⟩|⟨s,t⟩
  · rw [c.inj _ _ hf (LocalView.guard_mem _ hi) s, c.inj _ _ hg (LocalView.guard_mem _ hj) t,
      li,lj] at axis
    exact axis
  · rw [c.inj _ _ hf (LocalView.guard_mem _ hj) s, c.inj _ _ hg (LocalView.guard_mem _ hi) t,
      li,lj] at axis
    exact axis.symm

theorem signed_area (D : Model) (i : Nat) (hi : i < templateFaces.length) :
    let t := h1FaceTriangle D.p i
    0 < h1GuardOrientation D.j * orient t.a t.b t.c := by
  have m := h1_guard_face_area D.p D.j D.shape.guard D.shape.position _
    (LocalView.guard_mem i hi)
  dsimp only at m
  rw [h1_signed_orient] at m
  exact Lean.Grind.Preorder.lt_of_lt_of_le (inverse_positive _ (power_pos _)) m

private theorem signs (u v s : Rat) (hs : s = 1 ∨ s = -1)
    (hu : 0 < s * u) (hv : 0 < s * v) (a b d e : Fin 3)
    (ne : cornerSense a b ≠ cornerSense d e) :
    (0 < cornerSign a b * u ∧ cornerSign d e * v < 0) ∨
    (cornerSign a b * u < 0 ∧ 0 < cornerSign d e * v) := by
  rcases hs with rfl|rfl <;> cases x : cornerSense a b <;> cases y : cornerSense d e
  all_goals simp only [cornerSign,x,y,Bool.false_eq_true,↓reduceIte] at ne ⊢
  all_goals grind only

theorem opposite (D : Model) {i j : Nat} (hi : i < templateFaces.length)
    (hj : j < templateFaces.length) {a b d e : Fin 3} (ha : a ≠ b) (hd : d ≠ e)
    (ad : slot i a = slot j d) (be : slot i b = slot j e) (ne : cornerSense a b ≠ cornerSense d e) :
    let r := h1FaceTriangle D.p
    corner (r i) a = corner (r j) d ∧ corner (r i) b = corner (r j) e ∧
    Opposite (corner (r j) d) (corner (r j) e)
      (corner (r i) (remaining a b)) (corner (r j) (remaining d e)) := by
  intro r
  have agree {x y : Fin 3} (h : slot i x = slot j y) : corner (r i) x = corner (r j) y := by
    rw [show r = h1FaceTriangle D.p from rfl,h1_face_triangle_corner,h1_face_triangle_corner]
    exact congrArg D.p h
  refine ⟨agree ad,agree be,?_⟩
  have eq := orient_cornerSign (r i) a b ha
  rw [agree ad,agree be] at eq
  unfold Opposite
  rw [eq,orient_cornerSign _ _ _ hd]
  exact signs _ _ _ (h1_guard_orientation_unit D.j D.shape.guard)
    (signed_area D i hi) (signed_area D j hj) a b d e ne

end
end Bridge.GuardOrientation
