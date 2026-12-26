import Bridge.MixedStatic
import Bridge.PlaneDraw
import Bridge.ChainBoundaries

namespace Bridge.Forward.Mixed
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Ext SectionI.TheoremT SectionI.PropW
open SectionC.DyadicBounds SectionC.SourcePlacement SectionK.ExteriorGrid SectionK.MixedFaces
open SectionH.CountingExterior.ExteriorMesh SectionJ.Registered SectionJ.TheoremT.SourcePhase
open SingleCut Chain.Cuts
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 16000

abbrev Face := Bridge.Column.Triangle
abbrev faceNo (D : BinaryTarget.Data) := RegisteredPatch.num D id
def Like (a : Nat) (u : Face) := ∀ v, Bridge.Column.corner u v → ∃ r, limit v = sample a r

private theorem size_bound {x : Point Rat} {q : Nat} (e : sq x ≤ radius q * radius q) :
    n1 x ≤ 2 * radius q := by
  have u := n1_sq_le x
  have h := radius_pos q
  by_cases le : n1 x ≤ 2 * radius q
  · exact le
  · have l : 2 * radius q < n1 x := by grind only
    have := Rat.mul_lt_mul_of_pos_left l (show 0 < n1 x by grind only)
    have := Rat.mul_lt_mul_of_pos_right l (show 0 < 2 * radius q by grind only)
    have := Rat.mul_pos h h
    grind only

theorem roots {v : Nat} (h : v < 3) : fpPt v = limit v := by
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl|rfl|rfl <;> decide +kernel

theorem centre {v : Nat} (h : 3 ≤ v) : limit v = (1/2,centerY) := by
  unfold limit
  split <;> first | omega | split <;> first | omega | split <;> first | omega | rfl

theorem displacement {ι : Type} {d : Problem ι} {p q L : Nat} (H : Nat → Rat)
    (fine : Chain.Precision d p q L) (v : Nat) (hv : v < 3 + Padded.count d) :
    n1 (sub (Chain.Holonomy.pos (points d p q H) v) (limit v)) ≤ 2 * radius q := by
  by_cases c : v < 3
  · have e : Chain.Holonomy.pos (points d p q H) v = limit v := by
      have a := fixed_xy d p q H v
      rw [fixed_value,ite_eq_left c] at a
      exact a.trans (roots c)
    rw [e]
    apply size_bound
    have eq : sq (sub (limit v) (limit v)) = 0 := by simp only [sq,dot,sub]; grind only
    rw [eq]
    exact Rat.mul_nonneg (radius_nonneg _) (radius_nonneg _)
  · rw [centre (by omega : 3 ≤ v)]
    obtain ⟨w,mem,rfl⟩ := (here_iff (d:=d)).mpr ⟨by omega,hv⟩
    rw [Chain.Holonomy.pos,points,Chain.Patch.physical,Chain.Patch.projection _ fine w mem]
    exact size_bound (Chain.distance d fine w)

private theorem pay {E x y a : Point Rat} {q : Nat} (norm : n1 E ≤ 128)
    (err : n1 (sub x a) ≤ 2 * radius q) (qbig : 2000 ≤ q)
    (sep : radius 1854 ≤ PropW.side E a y) :
    radius 1900 ≤ PropW.side E x y := by
  have h := Rat.le_trans (det_abs_le E (sub x a))
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left err (n1_nonneg E))
      (Rat.mul_le_mul_of_nonneg_right norm (show 0 ≤ 2 * radius q by
        have := radius_nonneg q; grind only)))
  have slack : radius 1900 + 256 * radius 2000 ≤ radius 1854 := by decide +kernel
  have e : PropW.side E x y = PropW.side E a y - det E (sub x a) := by
    simp only [PropW.side,det,sub]
    grind only
  have := Rat.le_trans (le_abs _) h
  have := radius_mono 2000 q qbig
  grind only

variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
    (z : Scene I reg p q H C A k f mask)

include reg in
theorem label_member {u : Face} (hu : listed I u) (r : Fin 3) :
    Bridge.Column.corner u (GuardOrder.label D (faceNo D u) r) := by
  obtain ⟨o,read⟩ := reorders reg
  have e := (read u ((ColumnFaces.face_iff _ _).mp hu)).2 ((o u).inverse.index r)
  rw [inverse_index] at e
  rw [faceNo,e]
  exact corner_id _ _

theorem pressed {L : Nat} (fine : Chain.Precision I.problem p q L)
    {u : Face} (hu : listed I u) (r : Fin 3) :
    n1 (sub (corner (z.reference (faceNo D u)) r)
      (limit (GuardOrder.label D (faceNo D u) r))) ≤ 2 * radius q := by
  have hit : faceNo D u ∈ reg.join.patch.faces := List.mem_map.mpr ⟨u,hu,rfl⟩
  have eq := placed_column reg z.route z.frame _ hit r
  rw [show corner (z.reference (faceNo D u)) r = _ from eq]
  apply displacement _ fine
  have hi := (Chain.Patch.coherent _).below u ((ColumnFaces.face_iff _ _).mp hu) _
    (label_member (reg:=reg) hu r)
  rw [Bridge.Column.size] at hi
  have := Sequence.flags_count I.problem
  omega

theorem far {L : Nat} (fine : Chain.Precision I.problem p q L)
    (ready : Canonical reg mask) (qbig : 2000 ≤ q) (fbig : 1200 ≤ f)
    {u : Face} (hu : listed I u) {a : Nat} (ha : a < 5) (kind : Like a u)
    {j : Nat} (hj : j < 1797) (apart : commonRoot (shape a) (F0 j) = false) :
    Drawing.Apart (z.actual (faceNo D u)) (z.actual (reg.join.face j)) := by
  obtain ⟨E,norm,sep⟩ := separate I a j ha hj apart
  have hit : faceNo D u ∈ reg.join.patch.faces := List.mem_map.mpr ⟨u,hu,rfl⟩
  refine z.fixed_axis (ExteriorRoute.patch_bound reg.join reg.attachment hit)
    (ExteriorRoute.face_bound reg.join reg.attachment j hj) E (fun r s => .inl ?_)
  obtain ⟨t,eq⟩ := kind _ (label_member (reg:=reg) hu r)
  have err := pressed z fine hu r
  rw [eq] at err
  have e := congrArg (fun v => corner v ((order reg j).inverse.index s)) (z.placement fine ready j hj)
  simp only [Scene.localRef,corner_permute,inverse_index] at e
  rw [e]
  have := z.static_cost E norm
  have := z.reserve 1900 (by unfold fractionBits; omega)
  have := pay norm err qbig (sep t ((order reg j).inverse.index s))
  grind only

end
end Bridge.Forward.Mixed
