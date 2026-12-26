module

public import ConvexUnfolding.Nets.Strong.PairClasses
public import ConvexUnfolding.Nets.Fibers.FwdB2
public import ConvexUnfolding.Nets.Fibers.Retain

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The tree-fan alternative cannot occur for an unglued mesh pair

A common spatial corner of two hinged faces belongs to that hinge, since
otherwise the two faces would have the same three vertices. Following the
literal parent hinges of a fan therefore identifies its apex at both ends
in the retained-edge union-find.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.FanGlue

open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Strong
open MeshGlue (MeshIdentified meshGlueB)

private theorem hinge_apex (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (ht : GluedPart.NoTwinFaces m) (hd : LemmaP.CornersDistinct m)
    (ei : Nat) (he : ei<m.edges.length) (hb : mask.getD ei false=true)
    (a b : Fin 3) (h : spatialCorner (faceAt m (edgeAt m ei).face0).triangle a =
      spatialCorner (faceAt m (edgeAt m ei).face1).triangle b) :
    MeshIdentified m mask ((edgeAt m ei).face0,a.val) ((edgeAt m ei).face1,b.val) := by
  let e := edgeAt m ei
  obtain ⟨hf,hg,hfg,hlr,_,hl,hr⟩ := hm.2.2 ei he
  have inj (i j : Fin 3) (hij : spatialCorner (faceAt m e.face1).triangle i =
      spatialCorner (faceAt m e.face1).triangle j) : i=j := by
    apply Classical.byContradiction
    intro hne
    exact hd e.face1 hg i j hne hij
  by_cases ha : a=e.left0
  · have hbb : b=e.left1 := inj _ _ (h.symm.trans (ha ▸ hl))
    rw [ha,hbb]
    exact .left ei he hb
  by_cases ha' : a=e.right0
  · have hbb : b=e.right1 := inj _ _ (h.symm.trans (ha' ▸ hr))
    rw [ha',hbb]
    exact .right ei he hb
  exfalso
  apply ht e.face0 e.face1 hf hg hfg
  intro k
  by_cases hk : k=e.left0
  · exact ⟨e.left1,hk ▸ hl⟩
  by_cases hk' : k=e.right0
  · exact ⟨e.right1,hk' ▸ hr⟩
  rw [GluedPart.fin3_cases k e.left0 e.right0 a hlr ha ha' hk hk']
  exact ⟨b,h⟩

theorem mesh_hinge_of_parent (m : Mesh) (mask : List Bool)
    (hr : RouteValid m mask (traversal m mask)) (i j : Nat)
    (hj : j < CT.trF m mask) (h0 : 0<j)
    (hp : DeterministicTreeChecker.parent (CT.trIn m mask) j=i) :
    PairClasses.Hinge m mask (FwdB2.mfOf m mask i) (FwdB2.mfOf m mask j) := by
  let r := traversal m mask
  have hj' : j<r.length := by simpa [CT.trF,CT.trIn,r] using hj
  obtain ⟨_,he,hb,hc⟩ := hr.2.2.2.2.2.2.2.2.1 j h0 hj'
  have e : (visitAt r j).parent=i := by
    change DeterministicTreeChecker.parent (records m r) j=i at hp
    rwa [parent_record m r j hj'] at hp
  refine ⟨_, he, hb, ?_⟩
  change ((edgeAt m (visitAt r j).edge).face0=(visitAt r i).source ∧
        (edgeAt m (visitAt r j).edge).face1=(visitAt r j).source) ∨
    ((edgeAt m (visitAt r j).edge).face0=(visitAt r j).source ∧
        (edgeAt m (visitAt r j).edge).face1=(visitAt r i).source)
  rw [← e]
  rcases hc with h|h
  · exact Or.inl ⟨h.1,h.2.1⟩
  · exact Or.inr ⟨h.2.1,h.1⟩

private theorem identify_step (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (ht : GluedPart.NoTwinFaces m) (hd : LemmaP.CornersDistinct m)
    (hr : RouteValid m mask (traversal m mask)) (i j : Nat)
    (hi : i < CT.trF m mask) (hj : j < CT.trF m mask) (hjoin : FwdB2.JoinedT m mask i j)
    (a b : Fin 3) (h : spatialCorner (faceAt m (FwdB2.mfOf m mask i)).triangle a =
      spatialCorner (faceAt m (FwdB2.mfOf m mask j)).triangle b) :
    MeshIdentified m mask (FwdB2.mfOf m mask i,a.val) (FwdB2.mfOf m mask j,b.val) := by
  have he : PairClasses.Hinge m mask (FwdB2.mfOf m mask i) (FwdB2.mfOf m mask j) := by
    rcases hjoin with ⟨h0,hp⟩|⟨h0,hp⟩
    · exact mesh_hinge_of_parent m mask hr i j hj h0 hp
    · obtain ⟨k,hk,hbit,h⟩ := mesh_hinge_of_parent m mask hr j i hi h0 hp
      exact ⟨k,hk,hbit,Or.comm.mp h⟩
  obtain ⟨k,hk,hbit,⟨h1,h2⟩|⟨h2,h1⟩⟩ := he
  · rw [← h1,← h2] at h ⊢
    exact hinge_apex m mask hm ht hd k hk hbit a b h
  · rw [← h1,← h2] at h ⊢
    exact .symm (hinge_apex m mask hm ht hd k hk hbit b a h.symm)

private theorem chain_ends (m : Mesh) (mask : List Bool) (k : Nat → Fin 3)
    {l : List Nat} {i j : Nat}
    (hfirst : l.head?=some i) (hlast : l.getLast?=some j) (hc : FwdB2.FanChainT m mask l)
    (hs : ∀ a ∈ l, ∀ b ∈ l, FwdB2.JoinedT m mask a b →
      MeshIdentified m mask (FwdB2.mfOf m mask a,(k a).val) (FwdB2.mfOf m mask b,(k b).val)) :
    MeshIdentified m mask (FwdB2.mfOf m mask i,(k i).val) (FwdB2.mfOf m mask j,(k j).val) := by
  induction l generalizing i j with
  | nil => simp at hfirst
  | cons a tail ih =>
    have hai : a=i := Option.some.inj hfirst
    subst i
    cases tail with
    | nil =>
      have haj : a=j := Option.some.inj hlast
      rw [←haj]
      exact .refl _
    | cons b t =>
      exact .trans (hs a (by simp) b (by simp) hc.1)
        (ih rfl (by simpa using hlast) hc.2
          (fun u hu v hv h => hs u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv) h))

/-- The endpoints of every literal checker-record fan are glued at a corner. -/
theorem fan_has_marked_corner (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (ht : GluedPart.NoTwinFaces m) (hd : LemmaP.CornersDistinct m)
    (hr : RouteValid m mask (traversal m mask)) (i j : Nat) (hi : i<CT.trF m mask)
    (hj : j<CT.trF m mask) (hfan : FwdB2.FanT m mask i j) :
    ∃ c : Fin 3, meshGlueB m mask (FwdB2.mfOf m mask i) (FwdB2.mfOf m mask j) c.val = true := by
  classical
  let r := traversal m mask
  obtain ⟨l,v,hfirst,hlast,_,hchain,hpoint⟩ := hfan
  have cornerAt (n : Nat) (hn : n∈l) : ∃ c : Fin 3,
      spatialCorner (faceAt m (FwdB2.mfOf m mask n)).triangle c = v := by
    obtain ⟨hF,hp⟩ := hpoint n hn
    have hlen : n<r.length := by simpa [CT.trF,CT.trIn,r] using hF
    obtain ⟨k,hk⟩ : ∃ k : Fin 3, spatialCorner (DeterministicTreeChecker.face (records m r) n) k=v := by
      rcases hp with h|h|h
      · exact ⟨0,h.symm⟩
      · exact ⟨1,h.symm⟩
      · exact ⟨2,h.symm⟩
    rw [face_record m r n hlen, spatialCorner_spatial] at hk
    exact ⟨_,hk⟩
  let k (n : Nat) := if h : n∈l then Classical.choose (cornerAt n h) else (0 : Fin 3)
  have hkv (n : Nat) (hn : n∈l) : spatialCorner (faceAt m (FwdB2.mfOf m mask n)).triangle (k n) = v := by
    simpa [k,hn] using Classical.choose_spec (cornerAt n hn)
  have hid := chain_ends m mask k hfirst hlast hchain
    (fun a ha b hb hjn => identify_step m mask hm ht hd hr a b (hpoint a ha).1 (hpoint b hb).1
      hjn (k a) (k b) ((hkv a ha).trans (hkv b hb).symm))
  have mesh_range (n : Nat) (hn : n<CT.trF m mask) : FwdB2.mfOf m mask n<m.faces.length :=
    (hr.2.2.2.2.2.2.1 n (by simpa [CT.trF,CT.trIn,r] using hn)).1
  exact ⟨k i,(GluedPart.meshGlueB_iff m mask hm _ _ _ (mesh_range i hi)
    (mesh_range j hj) (k i).isLt).mpr ⟨(k j).val,(k j).isLt,hid⟩⟩

/-- A cross-assembly unglued pair cannot use the fan alternative in U(b). -/
theorem unglued_not_fan (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (ht : GluedPart.NoTwinFaces m) (hd : LemmaP.CornersDistinct m)
    (hr : RouteValid m mask (traversal m mask)) (i j : Nat) (hi : i<CT.trF m mask)
    (hj : j<CT.trF m mask)
    (hu : PairClasses.Unglued m mask (FwdB2.mfOf m mask i) (FwdB2.mfOf m mask j)) :
    ¬FwdB2.FanT m mask i j := by
  intro h
  obtain ⟨k,hk⟩ := fan_has_marked_corner m mask hm ht hd hr i j hi hj h
  rw [hu.2 k] at hk
  cases hk

end ConvexUnfolding.SectionJ.FanGlue

#print axioms ConvexUnfolding.SectionJ.FanGlue.unglued_not_fan
