import Bridge.ChainDevelopment
import Bridge.GuardRoot
import ConvexUnfolding.Nets.TheoremT.RigidTransport

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity ConnectedDevelopment
open RationalTreeDevelopment RationalDevelopmentCertificate SpatialDevelopmentCertificate
open CanonicalTreeUnfolding SectionI.TheoremT SectionI.Fib.CT SectionI.PropW
open SectionJ.TheoremT (affineLayout affinePoint affine_sub det_cmul_pair hinge_sq_ne)
open SectionJ.Fib (RefTreeGeometry)
open DeterministicTreeChecker (parent left right candidate)
open SingleCut Lean.Grind

theorem oriented (c b : Point Rat) (hc : sq c = 1) (u v w : Point Rat) :
    orient (affinePoint c b u) (affinePoint c b v) (affinePoint c b w) = orient u v w := by
  change det (sub (affinePoint c b v) (affinePoint c b u))
    (sub (affinePoint c b w) (affinePoint c b u)) = _
  rw [affine_sub,affine_sub,det_cmul_pair,hc,Rat.one_mul]
  rfl

theorem rigid {I : DeterministicTreeChecker.Input} {P : Nat → Fin 3 → Point Rat}
    {Lay : Nat → Triangle Rat} (ref : RefTreeGeometry I P Lay)
    (c b : Point Rat) (hc : sq c = 1) :
    RefTreeGeometry I P (affineLayout c b Lay) := by
  refine ⟨tree_map _ _ _ _ Lay _ ref.1,?_,?_⟩
  · intro i hi k l
    rw [affineLayout,corner_map,corner_map,affine_sub,sq_cmul,hc,Rat.one_mul]
    exact ref.2.1 i hi k l
  · intro i lo hi
    dsimp only [affineLayout]
    rw [corner_map]
    simp only [AffineNormalization.mapTriangle,Opposite,oriented c b hc]
    exact ref.2.2 i lo hi

noncomputable section
variable {ι : Type} {d : Problem ι} {p q L : Nat} {D : BinaryTarget.Data} {M : Mesh}
  {mask : List Bool}

def unit_base (D : BinaryTarget.Data) :=
  RationalArea.sq3 (RationalArea.sub3 (BinaryTarget.pointAt (BinaryTarget.points D) 1)
    (BinaryTarget.pointAt (BinaryTarget.points D) 0)) = 1

theorem base_metric (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (route : RouteValid M mask (traversal M mask))
    (base : unit_base D)
    (H : Nat → Rat) (p q : Nat) (X Lay : Nat → Triangle Rat)
    (phys : Unfolding (trIn M mask) X)
    (ref : RefTreeGeometry (trIn M mask) (GuardTree.flat D M mask (points d p q H)) Lay) :
    sq (hingeVec X 0) = 1 ∧ sq (hingeVec Lay 0) = 1 := by
  have lim : 0 < trF M mask := by rw [SectionI.Fib.RT.trF_eq]; exact route.2.2.1
  obtain ⟨h0,h1⟩ := GuardRoot.labels reg route
  change labs D M mask 0 0 = 0 at h0
  change labs D M mask 0 1 = 1 at h1
  have read (k : Fin 3) :
      spatialCorner (DeterministicTreeChecker.face (trIn M mask) 0) k =
        BinaryTarget.pointAt (BinaryTarget.points D) (labs D M mask 0 k) := by
    rw [Registered.physical reg.mesh route _ lim k |>.2,labs,
      ← Registered.label_exact_id reg.mesh route _ lim k,Registered.label]
    have h (v : Nat) : Registered.undo id v = v :=
      Registered.left_inverse (ρ:=id) (fun eq => eq) _
    rw [h]
  constructor
  · have e := (phys.2.1 0 lim).1
    have a := read 0
    have b := read 1
    rw [h0] at a
    rw [h1] at b
    change (DeterministicTreeChecker.face (trIn M mask) 0).a = _ at a
    change (DeterministicTreeChecker.face (trIn M mask) 0).b = _ at b
    rw [sideU,a,b,embed_self] at e
    exact e.trans base
  · have e := ref.2.1 0 lim 0 1
    change sq (hingeVec Lay 0) = sq (sub
      (Holonomy.pos (points d p q H) (labs D M mask 0 1))
      (Holonomy.pos (points d p q H) (labs D M mask 0 0))) at e
    rw [h0,h1,points,Holonomy.pos,Holonomy.pos,Patch.positions,Patch.positions,
      ite_eq_left (by omega : 1 < 3+Padded.count d),
      ite_eq_left (by omega : 0 < 3+Padded.count d),Patch.right,Patch.left] at e
    exact e.trans (by decide +kernel)

theorem aligned (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (route : RouteValid M mask (traversal M mask)) (fine : Precision d p q L)
    (base : unit_base D)
    (H : Nat → Rat) :
    let I := trIn M mask
    let P := points d p q H
    let X := candidate I
    let heights := GuardTree.height D M mask P
    ∃ Lay : Nat → Triangle Rat,
      Unfolding I X ∧ RefTreeGeometry I (GuardTree.flat D M mask P) Lay ∧
      FirstOrderField I.length (parent I) (left I) (right I) Lay heights
        (calculate M mask Lay heights) ∧
      (Lay 0).a = (X 0).a ∧ hingeVec Lay 0 = hingeVec X 0 ∧
      (∀ i, i < I.length → Nondegenerate (Lay i)) ∧
      (∀ i, i < I.length → (0 < orient (Lay i).a (Lay i).b (Lay i).c ↔
                            0 < orient (X i).a (X i).b (X i).c)) := by
  intro I P X heights
  obtain ⟨R,actual,ref,_,anchor,nd,sign⟩ := development reg route fine H
  obtain ⟨one,two⟩ := base_metric reg route base H p q X R actual ref
  let c := rootFactor R X
  have rot : cmul c (hingeVec R 0) = hingeVec X 0 :=
    rootFactor_spec R X (by rw [two]; decide +kernel)
  have hc := congrArg sq rot
  rw [sq_cmul,two,Rat.mul_one,one] at hc
  let Lay := affineLayout c (X 0).a R
  have valid : RefTreeGeometry I (GuardTree.flat D M mask P) Lay := rigid ref c _ hc
  have eq (i : Nat) : orient (Lay i).a (Lay i).b (Lay i).c = orient (R i).a (R i).b (R i).c :=
    oriented _ _ hc _ _ _
  have good (i : Nat) (hi : i < I.length) : Nondegenerate (Lay i) := by
    rw [Nondegenerate,eq]
    exact nd i hi
  have mesh := (HullEdgeIncidence.meshFromData_decomposition D M reg.mesh).2.2.2
  refine ⟨Lay,actual,valid,field D mesh route Lay (fun v => (P v).z) valid.1 good,?_,?_,good,?_⟩
  · change affinePoint c (X 0).a (R 0).a = _
    rw [anchor]
    apply Prod.ext <;> simp only [affinePoint,add,cmul,hinge] <;> grind only
  · exact (affine_sub c (X 0).a (R 0).b (R 0).a).trans rot
  · intro i hi
    rw [eq]
    exact sign i hi

end
end Bridge.Chain.Cuts
