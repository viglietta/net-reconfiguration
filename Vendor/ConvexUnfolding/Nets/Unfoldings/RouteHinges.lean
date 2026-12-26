module

public import ConvexUnfolding.Nets.Unfoldings.LabelledHinges

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Retained labelled hinge geometry from route validity
The inherited retained-edge proof is reused with its actual combinatorial
premises. Pairwise nonoverlap or checker acceptance is not required.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.MaskPermutation
  ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.ConnectedDevelopment
  ConvexUnfolding.MaskAdapter ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.CT
  ConvexUnfolding.SectionI.Fib.RT

theorem retained_route_hinge (m : Mesh) (mask : List Bool) (hm : MeshValid m) (hr : RouteValid m mask (traversal m mask))
    (labOf : RationalArea.Q3 → Nat) (p : Nat) (hp : p < m.edges.length)
    (hbit : mask.getD p false = true) :
    ∃ i, 0 < i ∧ i < trF m mask ∧
      ((sourceToOrder (traversal m mask) (edgeAt m p).face0 = DeterministicTreeChecker.parent (trIn m mask) i ∧
        sourceToOrder (traversal m mask) (edgeAt m p).face1 = i) ∨
       (sourceToOrder (traversal m mask) (edgeAt m p).face0 = i ∧
        sourceToOrder (traversal m mask) (edgeAt m p).face1 = DeterministicTreeChecker.parent (trIn m mask) i)) ∧
      labT labOf m mask i 0 = (edgeEnds labOf m p).1 ∧ labT labOf m mask i 1 = (edgeEnds labOf m p).2 ∧
      labT labOf m mask (DeterministicTreeChecker.parent (trIn m mask) i)
        (DeterministicTreeChecker.left (trIn m mask) i) = labT labOf m mask i 0 ∧
      labT labOf m mask (DeterministicTreeChecker.parent (trIn m mask) i)
        (DeterministicTreeChecker.right (trIn m mask) i) = labT labOf m mask i 1 := by
  have hrv := hr
  generalize hrd : traversal m mask = r at hr hrv
  obtain ⟨_, _, _, _, _, _, hinv, _, hlink, hcover⟩ := hr
  obtain ⟨i, hi0, hil, hie⟩ := hcover p hp hbit
  obtain ⟨hpi, _, _, hc⟩ := hlink i hi0 hil
  have hpl : (visitAt r i).parent < r.length := by omega
  have hiF : i < trF m mask := by rw [trF_eq, hrd]; exact hil
  have hval := records_valid m mask r hm hrv
  have hlv := hval.2.2 i hi0 (by rw [records_length]; exact hil)
  have hev := hm.2.2 p hp
  rw [hie] at hc
  have hpar : DeterministicTreeChecker.parent (trIn m mask) i = (visitAt r i).parent := by
    unfold trIn; rw [hrd]; exact parent_record m r i hil
  have hface : DeterministicTreeChecker.face (trIn m mask) i =
      spatial (visitAt r i).order (faceAt m (visitAt r i).source).triangle := by
    unfold trIn; rw [hrd]; exact face_record m r i hil
  have hsi := (hinv i hil).2
  have hsp := (hinv _ hpl).2
  obtain ⟨_, _, _, _, _, hsa, hsb⟩ := hev
  refine ⟨i, hi0, hiF, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpar]
    rcases hc with ⟨h0, h1, _⟩ | ⟨h1, h0, _⟩
    · exact Or.inl ⟨by rw [h0, hsp], by rw [h1, hsi]⟩
    · exact Or.inr ⟨by rw [h0, hsi], by rw [h1, hsp]⟩
  · unfold labT edgeEnds; rw [hface, spatialCorner_spatial, index0]
    rcases hc with ⟨_, h1, _, _, hf, _⟩ | ⟨_, h0, _, _, hf, _⟩
    · rw [hf, ← h1, hsa]
    · rw [hf, ← h0]
  · unfold labT edgeEnds; rw [hface, spatialCorner_spatial, index1]
    rcases hc with ⟨_, h1, _, _, _, hs⟩ | ⟨_, h0, _, _, _, hs⟩
    · rw [hs, ← h1, hsb]
    · rw [hs, ← h0]
  · unfold labT trIn
    unfold DeterministicTreeChecker.LinkValid at hlv
    rw [hrd, ← hlv.2.2.1]; rfl
  · unfold labT trIn
    unfold DeterministicTreeChecker.LinkValid at hlv
    rw [hrd, ← hlv.2.2.2]; rfl


theorem retained_route_label_opposite (m : Mesh) (mask : List Bool) (hm : MeshValid m) (hr : RouteValid m mask (traversal m mask))
    (labOf : RationalArea.Q3 → Nat) (q : Nat → Triangle Rat)
    (ht : TreeGlued (trF m mask) (DeterministicTreeChecker.parent (trIn m mask))
      (DeterministicTreeChecker.left (trIn m mask)) (DeterministicTreeChecker.right (trIn m mask)) q)
    (ho : HingeOpposite (trF m mask) (DeterministicTreeChecker.parent (trIn m mask))
      (DeterministicTreeChecker.left (trIn m mask)) (DeterministicTreeChecker.right (trIn m mask)) q)
    (hd : ∀ i, i<trF m mask → ∀ a b, RT.labT labOf m mask i a=RT.labT labOf m mask i b → a=b)
    (e : Nat) (he : e<m.edges.length) (hb : mask.getD e false=true)
    (i j : Nat)
    (hij : (sourceToOrder (traversal m mask) (edgeAt m e).face0=i ∧
        sourceToOrder (traversal m mask) (edgeAt m e).face1=j) ∨
      (sourceToOrder (traversal m mask) (edgeAt m e).face0=j ∧
        sourceToOrder (traversal m mask) (edgeAt m e).face1=i))
    (a b c d : Fin 3)
    (ha : RT.labT labOf m mask i a=(RT.edgeEnds labOf m e).1)
    (hb' : RT.labT labOf m mask i b=(RT.edgeEnds labOf m e).2)
    (hc' : RT.labT labOf m mask j c=(RT.edgeEnds labOf m e).1)
    (hd' : RT.labT labOf m mask j d=(RT.edgeEnds labOf m e).2) :
    Opposite (corner (q i) a) (corner (q i) b)
      (corner (q i) (remaining a b)) (corner (q j) (remaining c d)) := by
  obtain ⟨t,ht0,htt,hf,hc0,hc1,hpl,hpr⟩ := retained_route_hinge m mask hm hr labOf e he hb
  obtain ⟨hpt,hqa,hqb⟩ := ht t ht0 htt
  have hpf : DeterministicTreeChecker.parent (trIn m mask) t<trF m mask := by omega
  have hop := ho t ht0 htt
  have hnodes : (i=DeterministicTreeChecker.parent (trIn m mask) t ∧ j=t) ∨
      (i=t ∧ j=DeterministicTreeChecker.parent (trIn m mask) t) := by
    rcases hij with hij|hij <;> rcases hf with hf|hf <;> omega
  rcases hnodes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hae := hd _ hpf a _ (ha.trans (hc0.symm.trans hpl.symm))
    have hbe := hd _ hpf b _ (hb'.trans (hc1.symm.trans hpr.symm))
    have hce := hd _ htt c 0 (hc'.trans hc0.symm)
    have hde := hd _ htt d 1 (hd'.trans hc1.symm)
    subst a; subst b; subst c; subst d
    simpa [hqa,hqb,show remaining 0 1=2 from rfl,corner] using hop
  · have hae := hd _ htt a 0 (ha.trans hc0.symm)
    have hbe := hd _ htt b 1 (hb'.trans hc1.symm)
    have hce := hd _ hpf c _ (hc'.trans (hc0.symm.trans hpl.symm))
    have hde := hd _ hpf d _ (hd'.trans (hc1.symm.trans hpr.symm))
    subst a; subst b; subst c; subst d
    simpa [show remaining 0 1=2 from rfl,corner] using opposite_symm _ _ _ _ hop


#print axioms retained_route_label_opposite
end ConvexUnfolding.SectionJ.Development
