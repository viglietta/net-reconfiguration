import Bridge.GuardHinge
import Bridge.GuardOrientation

namespace Bridge.GuardTransfer
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment CanonicalTreeUnfolding RationalArea
open SectionI SectionI.TheoremT SectionI.Fib.FwdA SectionI.H1Cert
open SectionJ.Registered SectionK.Saturation
open Disk GuardOrder
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 15000

def xy (P : Nat → Q3) (u : Nat) : Point Rat := ((P u).x,(P u).y)

structure Global (d : BinaryTarget.Data) {M : Mesh} {h : List Bool}
    (P : Nat → Q3) (k : Corners M h) : Prop where
  place : MaskGlued M h k.L
  opposite : MaskOpposite M h k.L
  metric : ∀ i, i < M.faces.length → ∀ x y : Fin 3,
    sq (sub (corner (k.L i) y) (corner (k.L i) x)) =
      sq (sub (xy P (label d i y)) (xy P (label d i x)))
  glue : FieldGluedMask M h k.U
  strain : FieldStrain M.faces.length k.L (fun i x => (P (label d i x)).z) 0 k.U

variable {d : BinaryTarget.Data} {M : Mesh} {h : List Bool} {P : Nat → Q3} {k : Corners M h}

private theorem ne_index (o : Order) {a b : Fin 3} (h : a ≠ b) : o.index a ≠ o.index b := by
  intro e
  have eq := congrArg o.inverse.index e
  rw [index_inverse,index_inverse] at eq
  exact h eq

theorem restrict (parsed : BinaryTarget.meshFromData d = some M) (valid : MeshValid M)
    (g : Global d P k) {b : Block} (c : Obstruction.Copy M b)
    (D : Model) (ord : Nat → Order)
    (bounds : ∀ i, i < templateFaces.length → c.num (LocalView.guardFace i) < M.faces.length)
    (links : ∀ i j, Link c h i j →
      Adjacent M h (c.num (LocalView.guardFace i)) (c.num (LocalView.guardFace j)))
    (source : Nat → Nat) (lookup : ∀ i, i < templateFaces.length → ∀ x : Fin 3,
      label d (c.num (LocalView.guardFace i)) ((ord i).index x) = source (slot i x))
    (profile : ∀ i, i < templateFaces.length → ∀ x : Fin 3,
      xy P (source (slot i x)) = D.p (slot i x) ∧
      (P (source (slot i x))).z = D.H (slot i x)) :
    LinearData D c h (ordered c ord k.L) (orderedV c ord k.U) := by
  have same {i j : Nat} (link : Link c h i j) {a f : Fin 3} (eq : slot i a = slot j f) :
      label d (c.num (LocalView.guardFace i)) ((ord i).index a) =
        label d (c.num (LocalView.guardFace j)) ((ord j).index f) := by
    rw [lookup i link.1,lookup j link.2.1,eq]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i hi x y
    simp only [ordered,corner_permute,h1_face_triangle_corner]
    rw [g.metric _ (bounds i hi),lookup i hi,lookup i hi,(profile i hi y).1,(profile i hi x).1]
    rfl
  · intro i j link
    obtain ⟨a,b,f,r,ab,fr,af,br,ne⟩ := GuardOrientation.aligned link
    obtain ⟨u,v,sep⟩ := GuardOrientation.opposite D link.1 link.2.1 ab fr af br ne
    have edge := links i j link
    refine ⟨a,b,f,r,fr,?_,?_,u,v,?_,sep⟩
    · simp only [ordered,corner_permute]
      exact (GuardHinge.agree parsed valid g.place g.glue edge (same link af)).1
    · simp only [ordered,corner_permute]
      exact (GuardHinge.agree parsed valid g.place g.glue edge (same link br)).1
    · simp only [ordered,corner_permute,index_remaining _ _ _ ab,index_remaining _ _ _ fr]
      exact GuardHinge.opposite parsed valid g.place g.glue g.opposite edge
        (ne_index _ ab) (ne_index _ fr) (same link af) (same link br)
  · intro i hi x y
    have eq := g.strain _ (bounds i hi) ((ord i).index x) ((ord i).index y)
    simp only [Rat.zero_mul,Rat.add_zero,lookup i hi,(profile i hi x).2,(profile i hi y).2] at eq
    simp only [ordered,orderedV,corner_permute]
    exact eq
  · intro i j link a f eq
    exact (GuardHinge.agree parsed valid g.place g.glue (links i j link) (same link eq)).2

variable {n : Nat} {flags : List Bool} (p : RegisteredPatch.Body d M flags id)
    (a : ExteriorRoute.Attach p.join) (H : Nat) (I : SingleCut.Instance n)

def Reference (flags : List Bool) (N H : Nat) (I : SingleCut.Instance n) (P : Nat → Q3) : Prop :=
  ∀ u, u < 901 →
    xy P (HullLabels.shift flags u) = Ext.fpPt u ∧
    (P (HullLabels.shift flags u)).z =
      (FixedReference.shape N (FixedReference.J I) (Padded.T I.problem) H u).z

theorem local_data (ref : Reference flags (ExteriorFrame.frame p.join).N H I P)
    (valid : MeshValid M) (g : Global d P k) (w : Nat × Nat) (hw : w ∈ guardWindows) :
    let c := DiskPhysical.copy p.join a w hw
    let t := FixedReference.guard (ExteriorFrame.frame p.join).N H I w hw
    ∃ o, LinearData t.model c h (ordered c o k.L) (orderedV c o k.U) := by
  intro c t
  obtain ⟨o,read⟩ := orders p a w hw
  refine ⟨o,restrict p.mesh valid g c t.model o (GuardOrder.valid p a w hw)
    (fun _ _ => GuardOrder.adjacent p a w hw)
    (fun z => HullLabels.shift flags (SectionC.FixedGuardData.guardVertex
      (guardSpec (guardWindows.idxOf w)) z)) read ?_⟩
  exact fun i hi x => ref _ (below w hw i hi x)

theorem corners_match (ref : Reference flags (ExteriorFrame.frame p.join).N H I P)
    (all : ∀ mask, MeshValid M → RouteValid M mask (traversal M mask) →
      ∃ k : Corners M mask, Global d P k ∧ digits (2 * Padded.count I.problem) ≤ k.d) :
    FixedReference.CornersMatch H I p.join a := by
  intro w hw c t mask valid route _
  obtain ⟨k,g,digits⟩ := all mask valid route
  obtain ⟨o,data⟩ := local_data p a H I ref valid g w hw
  exact ⟨k,o,data,digits⟩

end
end Bridge.GuardTransfer
