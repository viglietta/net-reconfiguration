module

public import ConvexUnfolding.Nets.Fibers.BadEdge

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Every retained label of an accepted mask is a tree hinge; gluing of TT's field across it

Let `MaskAdapter.check m mask = true`, `r = traversal m mask`, and let the tree faces be the
checker records `CT.trIn m mask` (tree index `i`, corners in the stored order). Vertex labels of
tree corners are read through any labelling `labOf` of spatial points:
`labT labOf m mask i k = labOf (corner k of tree face i)`.

Proved (no geometric hypothesis):
* `valid_of_check`: `MeshValid m` and `RouteValid m mask r`;
* `retained_is_hinge`: **every retained mesh edge `p` (`mask[p] = true`) is the hinge of a tree
  child `i`** (`0 < i < trF m mask`): its two faces have tree indices `{i, parent i}`
  (`sourceToOrder r`), the child's hinge corners `0`, `1` carry the labels of the edge ends
  `edgeEnds labOf m p` (face0's corners `left0`, `right0`), and the parent's corners `left i`,
  `right i` carry the same labels (from `RouteValid`'s coverage clause, `LinkMatches`,
  `Corresponds`, `EdgeValid`, and the checker's `LinkValid`);
* `retained_glue`: with TT's `FieldGlued (trF m mask) parent left right V`, the vertex field
  `CT.uOf (labT …) V` agrees on the two faces of every retained edge at both ends
  (via `CT.glue_of_hinge`);
* `glue_of_labels`: **the gluing hypothesis of the bundles** (`RootCoreT`'s
  "glued across every `¬ Kmask` edge", `CutCore`'s `hhinge`), for any star data `S`, `nb`, `lf`,
  given the identification `LabelId` of each star edge `zw` with a mesh edge `p` whose sorted label
  is `fullLabels N [p]`, whose faces are the tree faces `lf z w`, `lf w z`, and whose ends are
  `z`, `w`;
* `hhinge_badBlock`: the `hhinge` hypothesis of `CB.cutCore_badBlock` from `BE.badBlock_retained`
  and `glue_of_labels`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.RT

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.Fib.CT ConvexUnfolding.SectionI.Fib.MC
open ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

/-- Vertex label of corner `k` of tree face `i`. -/
def labT (labOf : RationalArea.Q3 → Nat) (m : Mesh) (mask : List Bool) (i : Nat) (k : Fin 3) : Nat :=
  labOf (spatialCorner (DeterministicTreeChecker.face (trIn m mask) i) k)

/-- Labels of the two ends of mesh edge `p` (corners `left0`, `right0` of `face0`). -/
def edgeEnds (labOf : RationalArea.Q3 → Nat) (m : Mesh) (p : Nat) : Nat × Nat :=
  (labOf (spatialCorner (faceAt m (edgeAt m p).face0).triangle (edgeAt m p).left0),
   labOf (spatialCorner (faceAt m (edgeAt m p).face0).triangle (edgeAt m p).right0))

theorem valid_of_check (m : Mesh) (mask : List Bool) (h : check m mask = true) :
    MeshValid m ∧ RouteValid m mask (traversal m mask) := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨(checkMesh_correct m).mp h.1.1, (checkRoute_correct m mask _).mp h.1.2⟩

theorem trF_eq (m : Mesh) (mask : List Bool) : trF m mask = (traversal m mask).length := by
  simp [trF, trIn, records]

theorem index0 (o : Order) : o.index 0 = o.first := rfl
theorem index1 (o : Order) : o.index 1 = o.second := rfl

/-- **Every retained mesh edge is the hinge of a tree child.** -/
theorem retained_is_hinge (m : Mesh) (mask : List Bool) (h : check m mask = true)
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
  obtain ⟨hm, hr⟩ := valid_of_check m mask h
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

/-- **TT's field is glued across every retained mesh edge.** -/
theorem retained_glue (m : Mesh) (mask : List Bool) (h : check m mask = true)
    (labOf : RationalArea.Q3 → Nat) (V : Nat → Fin 3 → Point Rat)
    (hG : FieldGlued (trF m mask) (DeterministicTreeChecker.parent (trIn m mask))
      (DeterministicTreeChecker.left (trIn m mask)) (DeterministicTreeChecker.right (trIn m mask)) V)
    (hd : ∀ i, i < trF m mask → labT labOf m mask i 0 ≠ labT labOf m mask i 1 ∧
      labT labOf m mask i 1 ≠ labT labOf m mask i 2 ∧ labT labOf m mask i 0 ≠ labT labOf m mask i 2)
    (p : Nat) (hp : p < m.edges.length) (hbit : mask.getD p false = true) (a b : Nat)
    (hab : (a, b) = edgeEnds labOf m p ∨ (b, a) = edgeEnds labOf m p) :
    uOf (labT labOf m mask) V (sourceToOrder (traversal m mask) (edgeAt m p).face0) a =
      uOf (labT labOf m mask) V (sourceToOrder (traversal m mask) (edgeAt m p).face1) a ∧
    uOf (labT labOf m mask) V (sourceToOrder (traversal m mask) (edgeAt m p).face0) b =
      uOf (labT labOf m mask) V (sourceToOrder (traversal m mask) (edgeAt m p).face1) b := by
  obtain ⟨i, hi0, hiF, hfaces, hl0, hl1, hpl, hpr⟩ := retained_is_hinge m mask h labOf p hp hbit
  have hdp : ∀ j, j < trF m mask → 0 < j → DeterministicTreeChecker.parent (trIn m mask) j < trF m mask := by
    intro j hj hj0
    obtain ⟨hm, hr⟩ := valid_of_check m mask h
    have hval := records_valid m mask _ hm hr
    have hlv := hval.2.2 j hj0 (by unfold trF at hj; exact hj)
    have h1 : DeterministicTreeChecker.parent (records m (traversal m mask)) j < j := hlv.1
    have h2 : j < (records m (traversal m mask)).length := hj
    show DeterministicTreeChecker.parent (records m (traversal m mask)) j < (records m (traversal m mask)).length
    omega
  have hab' : (a = labT labOf m mask i 0 ∧ b = labT labOf m mask i 1) ∨
      (a = labT labOf m mask i 1 ∧ b = labT labOf m mask i 0) := by
    rw [hl0, hl1]
    rcases hab with e | e
    · exact Or.inl ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    · exact Or.inr ⟨congrArg Prod.snd e, congrArg Prod.fst e⟩
  have g := glue_of_hinge (trF m mask) _ _ _ (labT labOf m mask) V hG hd hdp i hi0 hiF hpl hpr a b hab'
  rcases hfaces with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · rw [e0, e1]; exact ⟨g.1.symm, g.2.symm⟩
  · rw [e0, e1]; exact g

/-- Identification of the star edges `zw` (`z ∈ S`, `w ∈ nb z`) with mesh edges: a mesh edge `p`
whose sorted label is `fullLabels N [p]`, whose faces are the tree faces `lf z w`, `lf w z`, and whose
ends are `z`, `w`. -/
def LabelId (N : Nat) (m : Mesh) (mask : List Bool) (labOf : RationalArea.Q3 → Nat)
    (lf : Nat → Nat → Nat) (S : List Nat) (nb : Nat → List Nat) : Prop :=
  ∀ z ∈ S, ∀ w ∈ nb z, ∃ p, p < (fullLabels N).length ∧ (fullLabels N).getD p (0,0) = (min z w, max z w) ∧
    p < m.edges.length ∧
    ((sourceToOrder (traversal m mask) (edgeAt m p).face0 = lf z w ∧
      sourceToOrder (traversal m mask) (edgeAt m p).face1 = lf w z) ∨
     (sourceToOrder (traversal m mask) (edgeAt m p).face0 = lf w z ∧
      sourceToOrder (traversal m mask) (edgeAt m p).face1 = lf z w)) ∧
    ((z, w) = edgeEnds labOf m p ∨ (w, z) = edgeEnds labOf m p)

/-- **The gluing hypothesis of the bundles**: glued across every uncut star edge. -/
theorem glue_of_labels (N : Nat) (m : Mesh) (mask : List Bool) (h : check m mask = true)
    (labOf : RationalArea.Q3 → Nat) (V : Nat → Fin 3 → Point Rat)
    (hG : FieldGlued (trF m mask) (DeterministicTreeChecker.parent (trIn m mask))
      (DeterministicTreeChecker.left (trIn m mask)) (DeterministicTreeChecker.right (trIn m mask)) V)
    (hd : ∀ i, i < trF m mask → labT labOf m mask i 0 ≠ labT labOf m mask i 1 ∧
      labT labOf m mask i 1 ≠ labT labOf m mask i 2 ∧ labT labOf m mask i 0 ≠ labT labOf m mask i 2)
    (lf : Nat → Nat → Nat) (S : List Nat) (nb : Nat → List Nat)
    (hId : LabelId N m mask labOf lf S nb) :
    ∀ z ∈ S, ∀ w ∈ nb z, ¬ Kmask N mask z w →
      uOf (labT labOf m mask) V (lf z w) z = uOf (labT labOf m mask) V (lf w z) z ∧
      uOf (labT labOf m mask) V (lf z w) w = uOf (labT labOf m mask) V (lf w z) w := by
  intro z hz w hw hK
  obtain ⟨p, hpl, hpe, hp, hfaces, hends⟩ := hId z hz w hw
  have hbit : mask.getD p false = true := by
    cases hb : mask.getD p false
    · exact absurd ⟨p, hpl, hpe, hb⟩ hK
    · rfl
  have g := retained_glue m mask h labOf V hG hd p hp hbit z w hends
  rcases hfaces with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · rw [e0, e1] at g; exact g
  · rw [e0, e1] at g; exact ⟨g.1.symm, g.2.symm⟩

/-- **`hhinge` of `CB.cutCore_badBlock`**, from the block bits and the gluing across retained labels. -/
theorem hhinge_badBlock (T' t : Nat) (ht : t < T') (m : Mesh) (mask : List Bool) (s : Bool)
    (hb : ((BE.SW (3*T') mask).drop (9*t)).take 9 = ConvexUnfolding.SectionG.DoubletClassification.badBlock s)
    (hnext : s = false → t + 1 < T' → bit (BE.SW (3*T') mask) (9*(t+1)) = true)
    (h : check m mask = true) (labOf : RationalArea.Q3 → Nat) (V : Nat → Fin 3 → Point Rat)
    (hG : FieldGlued (trF m mask) (DeterministicTreeChecker.parent (trIn m mask))
      (DeterministicTreeChecker.left (trIn m mask)) (DeterministicTreeChecker.right (trIn m mask)) V)
    (hd : ∀ i, i < trF m mask → labT labOf m mask i 0 ≠ labT labOf m mask i 1 ∧
      labT labOf m mask i 1 ≠ labT labOf m mask i 2 ∧ labT labOf m mask i 0 ≠ labT labOf m mask i 2)
    (rest : Nat → Nat → Nat) (gi : Nat → Nat)
    (hId : LabelId (3*T') m mask labOf (fun a b => gi (DS.lfP (3*T') rest a b))
      [285 + BE.kOf s t, 285 + BE.kOf s t + 1] (DS.nbS (3*T'))) :
    ∀ z ∈ [285 + BE.kOf s t, 285 + BE.kOf s t + 1], ∀ w ∈ DS.nbS (3*T') z,
      w ∉ [285 + BE.kOf s t, 285 + BE.kOf s t + 1] → ¬(z = 285 + BE.kOf s t ∧ w = BE.rOf s) →
      uOf (labT labOf m mask) V (gi (DS.lfP (3*T') rest z w)) z =
        uOf (labT labOf m mask) V (gi (DS.lfP (3*T') rest w z)) z ∧
      uOf (labT labOf m mask) V (gi (DS.lfP (3*T') rest z w)) w =
        uOf (labT labOf m mask) V (gi (DS.lfP (3*T') rest w z)) w := by
  intro z hz w hw hwS hzw
  exact glue_of_labels (3*T') m mask h labOf V hG hd _ _ _ hId z hz w hw
    (BE.badBlock_retained T' t ht mask s hb hnext z hz w hw hwS hzw)

end ConvexUnfolding.SectionI.Fib.RT
