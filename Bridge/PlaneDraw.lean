import Bridge.PlaneReference
import Bridge.PlaneMotion

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open SectionI SectionI.PropW SectionI.TheoremT SectionI.Val
open SectionC.DyadicBounds SectionC.CircuitBounds RationalArea
open RationalTreeDevelopment RationalDevelopmentCertificate
open SingleCut Chain.Cuts GuardErrors Lean.Grind
noncomputable section
set_option maxHeartbeats 650000
open CanonicalTreeUnfolding Chain.Patch
open GuardOrder (label)
open BinaryTarget (pointAt)
set_option maxRecDepth 15000

def Separate (f g : Column.Triangle) := ∀ x, Column.corner f x → ¬ Column.corner g x

theorem Separate.symm {f g : Column.Triangle} (h : Separate f g) : Separate g f :=
  fun i a b => h i b a

theorem restore_pair {v w : Triangle Rat} (r u : Order)
    (h : Drawing.Apart (permute r v) (permute u w)) : Drawing.Apart v w := by
  obtain ⟨E,o,l,b⟩ := h
  refine ⟨E,o,fun k => ?_,fun k => ?_⟩
  · simpa only [corner_permute,inverse_index] using l (r.inverse.index k)
  · simpa only [corner_permute,inverse_index] using b (u.inverse.index k)

def nameSet (D : BinaryTarget.Data) (i : Nat) (r : Order) (g : Column.Triangle) :=
  ∀ k, label D i (r.index k) = ids g k

def sourceLift {n : Nat} (I : Instance n) (p q : Nat) (g : Column.Triangle) :=
  faceLift (vertex I.problem p q) g

theorem level_bound {n : Nat} (I : Instance n) {p q L : Nat} (H : Nat)
    (fine : Chain.Precision I.problem p q L)
    {f g : Column.Triangle} (hf : listed I f) (hg : listed I g) (missing : Separate g f)
    (i : Fin 3) : level (sourceLift I p q f) (sourceLift I p q g i) < 0 := by
  obtain ⟨eq,b⟩ := chart_entry I p q H hg (corner_id g i)
  have l := off_face I p q H fine hf b (missing _ (corner_id g i))
  rw [eq] at l
  exact l

namespace Scene
variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
    (z : Scene I reg p q H C A k f mask)

def placedLift (i : Nat) (o : Order) (g : Column.Triangle) : Lift :=
  fun j => topPoint (corner (z.actual i) (o.index j)) (sourceLift I p q g j)

theorem place_eq {i : Nat} (hi : i ∈ reg.join.patch.faces) {o : Order} {g : Column.Triangle}
    (hg : listed I g) (ord : nameSet D i o g) (j : Fin 3) :
    corner (z.reference i) (o.index j) = Chain.Faces.xy (sourceLift I p q g j) := by
  have e := placed_column reg z.route z.frame i hi (o.index j)
  rw [ord j] at e
  have eq := (chart_entry I p q H hg (corner_id g j)).1
  rw [Chart.at_index I p q H (chart_entry I p q H hg (corner_id g j)).2] at eq
  change corner (z.reference i) (o.index j) =
    Chain.Faces.xy (GuardReady.chart I p q H (ids g j)) at e
  rw [eq] at e
  exact e

theorem moving {i : Nat} (hi : i ∈ reg.join.patch.faces) {o : Order} {g : Column.Triangle}
    (hg : listed I g) (ord : nameSet D i o g) (bit : C = Concrete.bits I p q H) (j : Fin 3) :
    Move (C+2) (expense M C A k) (sourceLift I p q g j) (z.placedLift i o g j) := by
  apply z.motion (ExteriorRoute.patch_bound reg.join reg.attachment hi) _ _
    (z.place_eq hi hg ord j)
  have ⟨e,h⟩ := chart_entry I p q H hg (corner_id g j)
  rw [bit,sourceLift,faceLift,← e]
  exact Emit.points_bits _ _ h

theorem away {L : Nat} (fine : Chain.Precision I.problem p q L)
    (bit : C = Concrete.bits I p q H) (budget : frameBits M C A+4+14*(C+2)+9 ≤ k)
    {i j : Nat} (hi : i ∈ reg.join.patch.faces) (hj : j ∈ reg.join.patch.faces)
    (sep : ∀ a b, label D i a ≠ label D j b) :
    Drawing.Apart (z.actual i) (z.actual j) := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hi
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hj
  obtain ⟨o,read⟩ := reorders reg
  have og := (read g ((ColumnFaces.face_iff _ _).mp hg)).2
  have ow := (read w ((ColumnFaces.face_iff _ _).mp hw)).2
  have dis : Separate g w := by
    intro x gx wx
    have locate (t : Column.Triangle) (m : Column.corner t x) : ∃ j, ids t j = x := by
      rcases m with rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    obtain ⟨a,ea⟩ := locate _ gx
    obtain ⟨b,eb⟩ := locate _ wx
    exact sep _ _ ((og a).trans (ea.trans (eb.symm.trans (ow b).symm)))
  apply restore_pair (o g) (o w)
  refine stable_pair (safe budget) (by omega) (z.moving hi hg og bit) (z.moving hj hw ow bit)
    ?_ ?_ (Roof.oriented I.problem fine hg) (Roof.oriented I.problem fine hw)
    (level_bound I H fine hg hw dis.symm) (level_bound I H fine hw hg dis)
  · intro a
    rw [corner_permute]
    exact ⟨rfl,rfl⟩
  · intro a
    rw [corner_permute]
    exact ⟨rfl,rfl⟩
end Scene
end
end Bridge.Forward
