module

public import ConvexUnfolding.Nets.TheoremT.ModelField
public import ConvexUnfolding.Nets.TheoremT.TableGeometry
public import ConvexUnfolding.Nets.Unfoldings.FieldNormalize

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exterior record orders and field transport to the literal layout

Each chosen order is tied to actual checker labels. Heights and intrinsic
metrics are derived from those labels, including reflected lower faces.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.RationalTriangleTransfer
open ConvexUnfolding.AffineNormalization
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

noncomputable section

theorem exterior_record_orders (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask)) :
    ∃ ord : Nat → Order, ∀ q, q<1797 → ∀ k : Fin 3,
      Labels.recordLabel x mask (exteriorTreeFace x mask q) ((ord q).index k)=
        Labels.labelAt ((extFaces (srcN x)).getD q (0,0,0)) k := by
  have hp : ∀ q, ∃ p : Order, q<1797 → ∀ k : Fin 3,
      Labels.recordLabel x mask (exteriorTreeFace x mask q) (p.index k)=
        Labels.labelAt ((extFaces (srcN x)).getD q (0,0,0)) k := by
    intro q
    by_cases hq : q<1797
    · obtain ⟨p,hp⟩ := full_face_record_order x src hx mask hr (q+(2*srcN x+1))
        (by unfold nFaces; omega)
      rw [full_face_exterior] at hp
      refine ⟨p.inverse,fun _ k => ?_⟩
      change Labels.recordLabel x mask (Labels.faceInTree x mask (q+(2*srcN x+1))) (p.inverse.index k)=_
      rw [hp,inverse_index]
    · exact ⟨.abc,fun h => False.elim (hq h)⟩
  exact ⟨fun q => Classical.choose (hp q),fun q => Classical.choose_spec (hp q)⟩

theorem nominal_corner_table (P : Nat → Q2) (N : Nat) (e : W) (q : Nat) (k : Fin 3) :
    corner (nominalLayout P N e q) k=tableCorner P N e q k := by
  rw [nominalLayout_corner]
  rfl

theorem exterior_order_metric (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (q : Nat → Triangle Rat)
    (hq : Fib.RefTreeGeometry (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (ord : Nat → Order)
    (hord : ∀ f, f<1797 → ∀ k : Fin 3,
      Labels.recordLabel x mask (exteriorTreeFace x mask f) ((ord f).index k)=
        Labels.labelAt ((extFaces (srcN x)).getD f (0,0,0)) k)
    (e : W) (f : Nat) (hf : f<1797) (k l : Fin 3) :
    sq (sub (corner (permute (ord f) (q (exteriorTreeFace x mask f))) l)
      (corner (permute (ord f) (q (exteriorTreeFace x mask f))) k))=
      sq (sub (corner (nominalLayout (refP o) (srcN x) e f) l)
        (corner (nominalLayout (refP o) (srcN x) e f) k)) := by
  rw [corner_permute,corner_permute,hq.2.1 _ (exterior_tree_lt x src hx mask hr f hf)]
  change sq (sub (refP o (Labels.recordLabel x mask (exteriorTreeFace x mask f) ((ord f).index l)))
    (refP o (Labels.recordLabel x mask (exteriorTreeFace x mask f) ((ord f).index k))))=_
  rw [hord f hf l,hord f hf k,nominal_corner_table,nominal_corner_table,
    table_corner_metric _ _ _ (actual_footprint coeffHeight x src hx o href) f hf l k]

theorem exterior_order_height (x mask : W) (o : SectionD.BinarySourceAssembly.Output)
    (ord : Nat → Order)
    (hord : ∀ f, f<1797 → ∀ k : Fin 3,
      Labels.recordLabel x mask (exteriorTreeFace x mask f) ((ord f).index k)=
        Labels.labelAt ((extFaces (srcN x)).getD f (0,0,0)) k)
    (e : W) (f : Nat) (hf : f<1797) (k : Fin 3) :
    Labels.recordHeight x o mask (exteriorTreeFace x mask f) ((ord f).index k)=
      nominalHeight (refP o) (refH o) (srcN x) e f k := by
  change refH o (Labels.recordLabel x mask (exteriorTreeFace x mask f) ((ord f).index k))=
    tableHeight (refP o) (refH o) (srcN x) e f k
  rw [hord f hf k,table_height_original _ _ _ _ f hf]

def exteriorFrameField (s t : Triangle Rat) (x mask : W) (ord : Nat → Order)
    (U : Nat → Fin 3 → Point Rat) (f : Nat) (k : Fin 3) : Point Rat :=
  pullVector s t (U (exteriorTreeFace x mask f) ((ord f).index k))

theorem exterior_order_field_strain (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (q : Nat → Triangle Rat)
    (U : Nat → Fin 3 → Point Rat)
    (hU : FieldStrain (Labels.recordInput x mask).length q (Labels.recordHeight x o mask) 0 U)
    (ord : Nat → Order)
    (hord : ∀ f, f<1797 → ∀ k : Fin 3,
      Labels.recordLabel x mask (exteriorTreeFace x mask f) ((ord f).index k)=
        Labels.labelAt ((extFaces (srcN x)).getD f (0,0,0)) k)
    (e : W) (s t : Triangle Rat)
    (hplace : ∀ f, f<1797 → permute (ord f) (q (exteriorTreeFace x mask f))=
      mapTriangle (AffineNormalization.normalize s t) (nominalLayout (refP o) (srcN x) e f)) :
    FieldStrain 1797 (nominalLayout (refP o) (srcN x) e)
      (nominalHeight (refP o) (refH o) (srcN x) e) 0 (exteriorFrameField s t x mask ord U) := by
  intro f hf k l
  have hs : ∀ a b : Fin 3,
      2*dot (sub (corner (permute (ord f) (q (exteriorTreeFace x mask f))) b)
        (corner (permute (ord f) (q (exteriorTreeFace x mask f))) a))
        (sub (U (exteriorTreeFace x mask f) ((ord f).index b))
          (U (exteriorTreeFace x mask f) ((ord f).index a)))=
      (nominalHeight (refP o) (refH o) (srcN x) e f b-nominalHeight (refP o) (refH o) (srcN x) e f a)*
      (nominalHeight (refP o) (refH o) (srcN x) e f b-nominalHeight (refP o) (refH o) (srcN x) e f a) := by
    intro a b
    have h := hU _ (exterior_tree_lt x src hx mask hr f hf) ((ord f).index a) ((ord f).index b)
    rw [exterior_order_height x mask o ord hord e f hf a,
      exterior_order_height x mask o ord hord e f hf b] at h
    simpa only [corner_permute,Rat.zero_mul,Rat.add_zero] using h
  have h := normalized_face_strain s t _ _ (hplace f hf) _ _ hs k l
  simpa only [exteriorFrameField,Rat.zero_mul,Rat.add_zero] using h

#print axioms exterior_record_orders
#print axioms exterior_order_field_strain
end
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
