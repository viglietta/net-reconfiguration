import FlatFollow
import RouteLocal

namespace NetSpace.Triangle.Input
open Bloom Spatial Search Atlas ConvexUnfolding TriangleSemantics RationalTriangleTransfer
open MaskAdapter RationalTreeDevelopment ConnectedDevelopment SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI.Strong MeshGlue
set_option maxHeartbeats 700000
noncomputable section
variable {x : Input} {d : Solid x.n} {a : x.Cut}

open ClosedContact
namespace Model
variable (h : Model x d a)
include h

theorem propagate {p q : d.Point} (walk : d.Glued p q) (k : Fin 3)
    (support : ∀ g, d.onFace g p.p → d.onFace g (x.vertex p.face k)) :
    ∃ l : Fin 3, MeshIdentified x.mesh (Bridge.hinges a) (p.face.val,k.val) (q.face.val,l.val) := by
  unfold Solid.Glued at walk
  induction walk generalizing k with
  | stay => exact ⟨k,.refl _⟩
  | @step u v t link _ ih =>
    rcases link with rfl | ⟨eq,j,b,c⟩ | ⟨eq,j,b,c⟩
    · exact ih k support
    · have edge := (h.links u.face v.face).mpr ⟨j,.inr ⟨c.symm,b.symm⟩⟩
      obtain ⟨l,lok⟩ := h.follow edge k (support v.face (eq.symm ▸ v.mem))
      obtain ⟨r,rok⟩ := ih l (by rw [← eq,← lok.1]; exact support)
      exact ⟨r,lok.2.trans rok⟩
    · have edge := (h.links u.face v.face).mpr ⟨j,.inl ⟨c.symm,b.symm⟩⟩
      obtain ⟨l,lok⟩ := h.follow edge k (support v.face (eq ▸ v.mem))
      obtain ⟨r,rok⟩ := ih l (by rw [eq,← lok.1]; exact support)
      exact ⟨r,lok.2.trans rok⟩

theorem positive {f g : x.Face} {b c e : ℝ} (bp : 0 ≤ b) (cp : 0 ≤ c) (ep : 0 ≤ e)
    (s : b+c+e=1) (on : d.onFace g (x.bary f b c e)) (k : Fin 3) (pos : pick k b c e ≠ 0) :
    d.onFace g (x.vertex f k) := by
  let gap (l : Fin 3) := d.offset g - dot (d.plane g) (x.vertex f l)
  have ge (l) : 0 ≤ gap l := sub_nonneg.mpr ((h.corner_mem f l).1 g)
  have zero : b * gap 0 + c * gap 1 + e * gap 2 = 0 := by
    have eq : dot (d.plane g) (mix b c e (x.vertex f 0) (x.vertex f 1) (x.vertex f 2)) =
        d.offset g := on.2
    simp only [mix,dot_plus,dot_right] at eq
    unfold gap
    linear_combination d.offset g * s - eq
  have z : pick k b c e * gap k = 0 := by
    have h1 := mul_nonneg bp (ge 0)
    have h2 := mul_nonneg cp (ge 1)
    have h3 := mul_nonneg ep (ge 2)
    have cases : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases cases with rfl|rfl|rfl
    · change b * gap 0 = 0; linarith
    · change c * gap 1 = 0; linarith
    · change e * gap 2 = 0; linarith
  exact ⟨(h.corner_mem f k).1, (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left pos)).symm⟩

theorem marked (st : d.Net) (f g : x.Face) :
    ContactGlued (x.planar d f) (x.planar d g)
      (fun k => meshGlueB x.mesh (Bridge.hinges a) f.val g.val k.val) := by
  intro p u v
  obtain ⟨b,c,e,bp,cp,ep,s,rfl⟩ := u
  obtain ⟨y,yin,eq⟩ := (h.boundary _ _).mp v
  have mem : d.onFace f (x.bary f b c e) := (h.closed _ _).mpr ⟨b,c,e,bp,cp,ep,s,rfl⟩
  rw [x.plane_comb _ _ _ _ _ s] at eq
  have walk := (d.net_iff.mp st) ⟨_,_,mem⟩ ⟨_,_,yin⟩ ((contact d mem yin).mp eq)
  refine ⟨b,c,e,bp,cp,ep,s,rfl,fun k no => ?_⟩
  by_contra nz
  obtain ⟨l,path⟩ := h.propagate walk k (fun j q => h.positive bp cp ep s q k nz)
  have hit := (GluedPart.meshGlueB_iff _ _ (BinaryTarget.meshFromData_valid _ _ x.good) _ _ _
    (x.face_lt f) (x.face_lt g) k.isLt).mpr ⟨l.val,l.isLt,path⟩
  exact Bool.noConfusion (hit.symm.trans no)

end Model
end
end NetSpace.Triangle.Input
