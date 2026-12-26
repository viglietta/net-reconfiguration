module

public import ConvexUnfolding.Nets.TheoremT.ModelField

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Actual corner strain, hinges and port values determine the literal selector

The input is a geometric corner field. Its coefficients are constructed by
`ModelField`; the propagation and first-component selector are the inherited
ones. The remaining premises are concrete corner gluing, source-port values,
and component coverage, suitable for transport from the full body.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

def SelectedCornerGlued (P : Nat → Q2) (N : Nat) (e : List Bool)
    (U : Nat → Fin 3 → Q2) : Prop :=
  ∀ h, h∈selectedHinges N e (layoutOf P N e) → ∀ a b : Fin 3,
    HGT.corner (lface (layoutOf P N e) h.1) a.val=
      HGT.corner (lface (layoutOf P N e) h.2.1) b.val →
    (HGT.corner (lface (layoutOf P N e) h.1) a.val=h.2.2.1 ∨
      HGT.corner (lface (layoutOf P N e) h.1) a.val=h.2.2.2) →
    U h.2.1 b=U h.1 a

def ModelPortValues (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (U : Nat → Fin 3 → Q2) (ph : List (Rat × Q2)) : Prop :=
  ∀ i, i<3 → ∃ a b : Fin 3, a≠b ∧
    corner (nominalLayout P N e (bridgeFace i)) a=lP P N (layoutOf P N e) i ∧
    nominalHeight P H N e (bridgeFace i) a=nominalHeight P H N e (bridgeFace i) b ∧
    U (bridgeFace i) a=phaseAt (ph.getD i (0,(0,0)))
      (corner (nominalLayout P N e (bridgeFace i)) a) ∧
    U (bridgeFace i) b=phaseAt (ph.getD i (0,(0,0)))
      (corner (nominalLayout P N e (bridgeFace i)) b)

theorem model_coefficients_glued (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (hP : FootprintAt P N) (hd : decode N e=true) (U : Nat → Fin 3 → Q2)
    (hs : FieldStrain 1797 (nominalLayout P N e) (nominalHeight P H N e) 0 U)
    (hg : SelectedCornerGlued P N e U)
    (h : Nat × Nat × (Nat × Nat)) (hm : h∈selectedHinges N e (layoutOf P N e)) :
    fieldAt P H N (layoutOf P N e) h.2.1 (modelCoefficients P H N e U h.2.1)
        (lP P N (layoutOf P N e) h.2.2.1)=
      fieldAt P H N (layoutOf P N e) h.1 (modelCoefficients P H N e U h.1)
        (lP P N (layoutOf P N e) h.2.2.1) ∧
    fieldAt P H N (layoutOf P N e) h.2.1 (modelCoefficients P H N e U h.2.1)
        (lP P N (layoutOf P N e) h.2.2.2)=
      fieldAt P H N (layoutOf P N e) h.1 (modelCoefficients P H N e U h.1)
        (lP P N (layoutOf P N e) h.2.2.2) := by
  obtain ⟨⟨i,j,hi,hj,_,ha,hb⟩,⟨k,l,hk,hl,_,hc,hd'⟩⟩ := hinge_corners P N e hd h hm
  obtain ⟨hf,hgg⟩ := selectedHinges_faces N e (layoutOf P N e) h hm
  have hua := model_coefficients_at_label P H N e hP hd U hs h.1 hf ⟨i,hi⟩
  have hub := model_coefficients_at_label P H N e hP hd U hs h.1 hf ⟨j,hj⟩
  have huc := model_coefficients_at_label P H N e hP hd U hs h.2.1 hgg ⟨k,hk⟩
  have hud := model_coefficients_at_label P H N e hP hd U hs h.2.1 hgg ⟨l,hl⟩
  dsimp only at hua hub huc hud
  rw [ha] at hua
  rw [hb] at hub
  rw [hc] at huc
  rw [hd'] at hud
  rw [hua,hub,huc,hud]
  exact ⟨hg h hm ⟨i,hi⟩ ⟨k,hk⟩ (ha.trans hc.symm) (Or.inl ha),
    hg h hm ⟨j,hj⟩ ⟨l,hl⟩ (hb.trans hd'.symm) (Or.inr hb)⟩

theorem model_coefficients_ports (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (hP : FootprintAt P N) (hd : decode N e=true) (U : Nat → Fin 3 → Q2)
    (hs : FieldStrain 1797 (nominalLayout P N e) (nominalHeight P H N e) 0 U)
    (ph : List (Rat × Q2)) (hp : ModelPortValues P H N e U ph) (i : Nat) (hi : i<3) :
    modelCoefficients P H N e U (bridgeFace i)=
      ((ph.getD i (0,(0,0))).1,sub2 (ph.getD i (0,(0,0))).2
        (capS P H N (layoutOf P N e) (bridgeFace i) (lP P N (layoutOf P N e) i))) := by
  obtain ⟨a,b,hab,ha,hh,hua,hub⟩ := hp i hi
  have hr := port_root_lt i
  rw [bridge_getD i hi] at hr
  have h := model_coefficients_of_port P H N e hP hd U hs (bridgeFace i) hr a b hab hh _ hua hub
  simpa only [ha] using h

/-- The actual corner field equals the full inherited source-aggregate model.
No separate coefficient function or field-correctness premise remains. -/
theorem sourceValue_eq_corners_of_ports (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (hP : FootprintAt P N) (hd : decode N e=true) (U : Nat → Fin 3 → Q2)
    (hs : FieldStrain 1797 (nominalLayout P N e) (nominalHeight P H N e) 0 U)
    (hg : SelectedCornerGlued P N e U) (s0 s : Rat) (m0 m : Q2)
    (hp : ModelPortValues P H N e U
      (sourcePhases (lP P N (layoutOf P N e)) s0 s m0.1 m0.2 m.1 m.2))
    (q : Nat) (hq : q<1797) (k : Fin 3)
    (hcov : ∃ i, i<3 ∧
      ((propagate P H N (layoutOf P N e) (selectedHinges N e (layoutOf P N e)) (bridgeFace i)).getD q none).isSome=true) :
    sourceValue P H N e s0 s m0 m q k.val=U q k := by
  rw [sourceValue_eq_field P H N e hP hd s0 s m0 m (modelCoefficients P H N e U)
    (model_coefficients_ports P H N e hP hd U hs _ hp)
    (model_coefficients_glued P H N e hP hd U hs hg) q k.val hcov,
    triList_getD_corner _ k.val k.isLt]
  exact model_coefficients_at_label P H N e hP hd U hs q hq k

#print axioms model_coefficients_glued
#print axioms model_coefficients_ports
#print axioms sourceValue_eq_corners_of_ports
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
