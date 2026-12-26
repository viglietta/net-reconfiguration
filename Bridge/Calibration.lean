import Bridge.GuardGeometry
import Bridge.GuardRigidity
import Bridge.CornerBounds

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Disk
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity MaskPermutation
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.AffineNormalization
open ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ
open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds

noncomputable section

def slot (i : Nat) (k : Fin 3) := HGT.corner (h1FaceAt i) k.val

theorem slot_mem (i : Nat) (k : Fin 3) : Bridge.Column.corner (LocalView.guardFace i) (slot i k) := by
  rcases CP.fin3 k with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

private theorem lookup (v : Nat → Fin 3 → Q2) (i : Nat) (hi : i < templateFaces.length)
    (k : Fin 3) : CT.uOf slot v i (slot i k) = v i k := by
  apply CT.uOf_corner
  exact of_decide_eq_true (List.all_eq_true.mp h1_distinct_checked _ (LocalView.guard_mem i hi))

variable {M : Mesh} {b : Block} (D : Model) (c : Obstruction.Copy M b) (h : List Bool)

theorem spoke_link (z : Nat) (hz : IsHelper z) (w : Nat) (hw : w ∈ h1Neighbours z)
    (kept : c.kept h z w) : Link c h (h1LeftFace z w) (h1LeftFace w z) := by
  obtain ⟨hf,a,b₁,_,az,bw⟩ := h1_spoke_face z hz w hw _ (Or.inl rfl)
  obtain ⟨hg,d,e,_,dz,ew⟩ := h1_spoke_face z hz w hw _ (Or.inr rfl)
  have diff : LocalView.guardFace (h1LeftFace z w) ≠ LocalView.guardFace (h1LeftFace w z) :=
    fun eq => h1_spoke_faces_ne z hz w hw (LocalView.guard_inj _ _ hf hg eq)
  have zw := ((h1_guard_neighbours z hz).2.2.2 w hw).2.2.1
  have mem {i : Nat} (k : Fin 3) {x : Nat} (atSlot : slot i k = x) :
      Bridge.Column.corner (LocalView.guardFace i) x :=
    atSlot ▸ slot_mem i k
  obtain ⟨i,hi,_,both⟩ := (c.index h).label _ _ z w
    (LocalView.guard_mem _ hf) (LocalView.guard_mem _ hg) diff zw
    (mem a az) (mem b₁ bw) (mem d dz) (mem e ew) kept
  exact ⟨hf,hg,i,hi,both⟩

structure LinearData (q : Nat → Triangle Rat) (v : Nat → Fin 3 → Q2) : Prop where
  fit : Fit c h q (h1FaceTriangle D.p)
  strain : ∀ i, i < templateFaces.length → ∀ k l : Fin 3,
    2*dot (sub (corner (q i) l) (corner (q i) k)) (sub (v i l) (v i k)) =
      (D.H (slot i l)-D.H (slot i k))*(D.H (slot i l)-D.H (slot i k))
  agree : ∀ i j, Link c h i j → ∀ a d : Fin 3, slot i a = slot j d → v i a = v j d

def ordered (ord : Nat → Order) (L : Nat → Triangle Rat) (i : Nat) :=
  permute (ord i) (L (c.num (LocalView.guardFace i)))

def orderedV (ord : Nat → Order) (U : Nat → Fin 3 → Q2) (i : Nat) (k : Fin 3) :=
  U (c.num (LocalView.guardFace i)) ((ord i).index k)

theorem calibrate (conn : b.Joined M h) (E : Expansion M h) (ord : Nat → Order)
    (bounds : ∀ i ∈ b.faces, i < M.faces.length)
    (data : LinearData D c h (ordered c ord E.L) (orderedV c ord E.U))
    (side : ∃ x : List Bool, E.C < TheoremT.sideGap x)
    (gap : E.Γ ≤ D.r*D.r / power 436) : Nonempty (View D c h E) := by
  let q := ordered c ord E.L
  let v := orderedV c ord E.U
  let s := h1FaceTriangle D.p 0
  let t := q 0
  let w := pulledField s t v
  let u := CT.uOf slot w
  have pos (z : Nat) (hz : z < 71) : D.p z = fpPt (FixedGuardData.guardVertex (guardSpec D.j) z) :=
    (D.shape.position z hz).trans (h1_footprint_image D.j z D.shape.guard hz).symm
  have nd : Nondegenerate s := footprint_nondegenerate D.j D.shape.guard D.p pos 0 atZero
  have gram : RootGram s t := data.fit.gram
  have place (i : Nat) (hi : i < templateFaces.length) :
      q i = mapTriangle (normalize s t) (h1FaceTriangle D.p i) := data.fit.common conn nd i hi
  have value (i : Nat) (hi : i < templateFaces.length) (k : Fin 3) :
      u i (slot i k) = pullVector s t (v i k) := lookup w i hi k
  refine ⟨⟨bounds,ord,s,t,nd,gram,u,?_,?_,side,gap,?_,?_⟩⟩
  · intro i hi k l
    have eq := normalized_face_strain s t (h1FaceTriangle D.p i) (q i) (place i hi)
      (fun k => D.H (slot i k)) (v i) (data.strain i hi) k l
    rw [h1_face_triangle_corner,h1_face_triangle_corner] at eq
    change 2*dot _ (sub (u i (slot i l)) (u i (slot i k))) = _
    rw [value _ hi l,value _ hi k]
    exact eq
  · intro z hz y hy kept
    obtain ⟨hf,a,b₁,_,az,by'⟩ := h1_spoke_face z hz y hy _ (Or.inl rfl)
    obtain ⟨hg,d,e,_,dz,ey⟩ := h1_spoke_face z hz y hy _ (Or.inr rfl)
    have agree (k l : Fin 3) (x : Nat)
        (hx : slot (h1LeftFace z y) k = x) (hy' : slot (h1LeftFace y z) l = x) :
        u (h1LeftFace z y) x = u (h1LeftFace y z) x := by
      have same := data.agree _ _ (spoke_link c h z hz y hy kept) k l (hx.trans hy'.symm)
      exact (hx ▸ value _ hf k).trans ((congrArg (pullVector s t) same).trans
        (hy' ▸ value _ hg l).symm)
    exact ⟨agree a d z az dz,agree b₁ e y by' ey⟩
  · intro i hi
    have eq : mapTriangle (inversePoint s t) (q i) = h1FaceTriangle D.p i := by
      rw [place i hi]
      simp only [mapTriangle,inversePoint_normalize s t nd gram]
    rw [LocalSigns.draw,inverseLayout,← LocalView.map_permute]
    exact congrArg (mapTriangle (h1Signed _)) eq
  · intro i hi
    funext k
    exact congrArg (h1Signed _) (value _ hi k).symm

structure Corners (M : Mesh) (h : List Bool) where
  X : Nat → Triangle Rat
  L : Nat → Triangle Rat
  U : Nat → Fin 3 → Q2
  t : Rat
  B : Rat
  a : Nat
  d : Nat
  realized : MaskUnfolding M h X
  bound : CornerBounds.Bounds M.faces.length X L U t (t*t*B) B B
  size : B ≤ power a
  small : t ≤ radius (a+a+d+10)

variable {h}

def Corners.expand (k : Corners M h) : Expansion M h where
  X := k.X
  L := k.L
  U := k.U
  C := CornerBounds.loss k.t k.B
  Γ := CornerBounds.loss k.t k.B
  realized := k.realized
  approx := CornerBounds.uniform k.bound (Rat.le_trans k.small (radius_le_one _))

theorem Corners.margin (k : Corners M h) : CornerBounds.loss k.t k.B < radius k.d :=
  CornerBounds.precision _ _ k.bound.rad k.size k.small

def Controlled (F : Frame M) : Prop :=
  ∀ b ∈ F.guards, ∃ (c : Obstruction.Copy M b) (D : Model),
    (∀ i ∈ b.faces, i < M.faces.length) ∧
    ∀ h, MeshValid M → RouteValid M h (traversal M h) → b.Joined M h →
      ∃ (k : Corners M h) (ord : Nat → Order),
        LinearData D c h (ordered c ord k.L) (orderedV c ord k.U) ∧
        (∃ x : List Bool, radius k.d ≤ TheoremT.sideGap x) ∧ radius k.d ≤ D.r*D.r / power 436

theorem estimates {F : Frame M} (control : Controlled F) : Estimates F := by
  intro b hb
  obtain ⟨c,A,bounds,make⟩ := control b hb
  refine ⟨c,A,?_⟩
  intro h mesh route conn
  obtain ⟨k,ord,linear,⟨x,hx⟩,gap⟩ := make h mesh route conn
  have small := k.margin
  exact ⟨k.expand,calibrate A c h conn k.expand ord bounds linear
    ⟨x,show CornerBounds.loss k.t k.B < TheoremT.sideGap x by grind only⟩
    (Rat.le_trans (Rat.le_of_lt small) gap)⟩

theorem of_corners {F : Frame M} (control : Controlled F) : Obstruction.Rejects F :=
  reject (estimates control)

end
end Bridge.Disk
