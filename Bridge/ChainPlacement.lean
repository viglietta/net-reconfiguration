import Bridge.ChainHinges

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment CanonicalTreeUnfolding AffineNormalization
open RationalDevelopmentCertificate ConnectedDevelopment
open SectionI SectionI.H1Cert SectionI.TheoremT SectionI.Fib.CT SectionI.Fib.FwdA
open SectionJ.Fib (RefTreeGeometry)
open SectionJ.Development
open BinaryTarget (Data)
open Patch ColumnFaces SingleCut

noncomputable section
set_option maxHeartbeats 800000
variable {ι : Type} {d : Problem ι} {p q L : Nat} {D : Data} {M : Mesh}
  {mask : List Bool}

private theorem ne_index (o : Order) {a b : Fin 3} (h : a ≠ b) : o.index a ≠ o.index b := by
  intro e
  have eq := congrArg o.inverse.index e
  rw [index_inverse,index_inverse] at eq
  exact h eq

def Joined (reg : RegisteredPatch.Body D M (Sequence.flags d) id) (mask : List Bool) :=
  Dual.Conn Column.corner (reg.full.kept mask) (Column.build (Sequence.flags d)).faces

theorem placement (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (route : RouteValid M mask (traversal M mask)) (fine : Precision d p q L)
    (conn : Joined reg mask) (H : Nat → Rat) (Lay : Nat → Triangle Rat)
    (ref : RefTreeGeometry (trIn M mask) (GuardTree.flat D M mask (points d p q H)) Lay) :
    let s := sketch d p q (1,2,3)
    Nondegenerate s ∧ ∃ t : Triangle Rat, RootGram s t ∧
      ∀ f ∈ faces (Sequence.flags d), ∀ k,
        let i := addr D M mask f
        corner (Lay i) k = normalize s t (GuardTree.flat D M mask (points d p q H) i k) := by
  intro s
  let T := (Column.build (Sequence.flags d)).faces
  let num := RegisteredPatch.num D id
  let P := points d p q H
  let A := originalLayout (traversal M mask) Lay
  have mesh := (HullEdgeIncidence.meshFromData_decomposition D M reg.mesh).2.2.2
  obtain ⟨place,opp⟩ := original_tree_geometry M mask _ mesh route Lay ref.1 ref.2.2
  obtain ⟨o,digits⟩ := reorders reg
  let Q := fun f => permute (o f) (A (num f))
  let R := sketch d p q
  let t := Q (1,2,3)
  have seed : T (1,2,3) := (face_iff _ _).mp (by simp [faces])
  have nd : Nondegenerate s := Rat.ne_of_gt (sketch_ccw fine seed)
  have own (f : Column.Triangle) (hf : T f) (k : Fin 3) :
      let i := addr D M mask f
      let j := (visitAt (traversal M mask) i).order.inverse.index ((o f).index k)
      GuardTree.flat D M mask P i j = corner (R f) k := by
    intro i j
    have lab : labs D M mask i j = ids f k :=
      (GuardTree.name reg.mesh route _ (digits f hf).1 _).trans ((digits f hf).2 k)
    change GuardTransfer.xy P (labs D M mask i j) = _
    rw [lab]
    exact inside d p q H hf k
  have metric (f : Column.Triangle) (hf : T f) (k l : Fin 3) :
      sq (sub (corner (Q f) l) (corner (Q f) k)) =
      sq (sub (corner (R f) l) (corner (R f) k)) := by
    simp only [Q,A,originalLayout,corner_permute]
    rw [← own f hf k,← own f hf l]
    exact ref.2.1 _ (GuardTree.limit route _ (digits f hf).1) _ _
  have gram : RootGram s t := rootGram_of_corner_metrics _ _ (metric _ seed)
  have zero : FieldGluedMask M mask (fun _ _ => (0,0)) := fun _ _ _ => ⟨rfl,rfl⟩
  have common (f : Column.Triangle) (hf : T f) : Q f = mapTriangle (normalize s t) (R f) := by
    have path := conn (1,2,3) f seed hf
    clear hf
    induction path with
    | refl => exact (normalize_root s t nd gram).symm
    | @tail g f _ edge ih =>
      have adj := mesh_hinge reg edge
      obtain ⟨a,b,c,e,ab,ce,ac,be,h₁,h₂,sep⟩ := sketch_hinge fine edge
      have same {x y : Fin 3} (h : ids g x = ids f y) :
          GuardOrder.label D (num g) ((o g).index x) =
            GuardOrder.label D (num f) ((o f).index y) :=
        ((digits g edge.1).2 x).trans (h.trans ((digits f edge.2.1).2 y).symm)
      have joined {x y : Fin 3} (h : ids g x = ids f y) :
          corner (Q g) x = corner (Q f) y := by
        simp only [Q,corner_permute]
        exact (GuardHinge.agree reg.mesh mesh place zero adj (same h)).1
      have opposite : Opposite (corner (Q f) c) (corner (Q f) e)
          (corner (Q g) (remaining a b)) (corner (Q f) (remaining c e)) := by
        simp only [Q,corner_permute,index_remaining _ _ _ ab,index_remaining _ _ _ ce]
        exact GuardHinge.opposite reg.mesh mesh place zero opp adj
          (ne_index _ ab) (ne_index _ ce) (same ac) (same be)
      apply placed_triangle_unique _ _ c e ce _ _ _ (corner (Q g) (remaining a b)) opposite
      · rw [ih]
        simp only [corner_map]
        exact normalize_opposite s t nd gram _ _ _ _ sep
      · rw [← joined ac,ih,corner_map,corner_map]
        exact congrArg _ h₁
      · rw [← joined be,ih,corner_map,corner_map]
        exact congrArg _ h₂
      · intro k l
        rw [corner_map,corner_map,normalize_squared_distance _ _ nd gram]
        exact metric _ edge.2.1 k l
  refine ⟨nd,t,gram,?_⟩
  intro f mem k i
  have hf := (face_iff _ _).mp mem
  let v := (visitAt (traversal M mask) i).order
  let j := (o f).inverse.index (v.index k)
  have atIndex : v.inverse.index ((o f).index j) = k := by
    dsimp only [j]
    rw [inverse_index,index_inverse]
  have value := own f hf j
  have eq := congrArg (fun u => corner u j) (common f hf)
  simp only [Q,A,originalLayout,corner_permute,corner_map] at eq
  change corner (Lay i) (v.inverse.index ((o f).index j)) = _ at eq
  change GuardTree.flat D M mask P i (v.inverse.index ((o f).index j)) = _ at value
  rw [atIndex,← value] at eq
  rw [atIndex] at eq
  exact eq

end
end Bridge.Chain.Cuts
