module

public import ConvexUnfolding.Nets.TheoremT.Statement

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Theorem T: an overlap in any unfolding makes the checkers reject

Module `ConvexUnfolding.Nets.TheoremT.Overlap`, namespace `ConvexUnfolding.SectionI.TheoremT`.

Proved (over any ordered field `K` of the inherited development semantics):

* `hingeOpposite_of_disjoint`: a pairwise disjoint glued development of nondegenerate faces puts every
  child on the side opposite to its parent's third corner;
* `rooted_unique_opp`: two glued developments with the same metric data, the same root, nondegenerate
  faces and children opposite their parents coincide (the inherited `rooted_tree_unique` with the
  disjointness hypothesis weakened to `HingeOpposite`);
* `disjoint_transfer`: if one such development is pairwise disjoint then every other one is (after the
  root isometry they coincide);
* **`disjoint_of_check`, `check_false_of_overlap`**: if `DeterministicTreeChecker.check input = true`
  then every `Unfolding` of `input` is pairwise disjoint; hence an `OverlapWitness` in any unfolding
  forces `check input = false`;
* **`mask_disjoint_of_check`, `mask_check_false_of_overlap`**: the same for `MaskAdapter.check m mask`
  and `MaskUnfolding`s in the original face numbering;
* `overlap_of_map`: overlap witnesses pull back along injective combination-preserving maps (so a witness found in
  a normalised frame, e.g. W's similarity, is a witness for the unfolding itself).

This is the direction "two developed triangles overlap ⇒ the mask is rejected" used by FHT Theorems H1,
H2 (FIB §7.4 item 4). Nothing about the constructor is used.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTriangleTransfer ConvexUnfolding.AffineNormalization
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
  ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.SpatialDevelopmentCertificate
  ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.DeterministicTreeChecker
  ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.FieldExtensionCertificate

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem opposite_symm (a b c d : Point K) (h : Opposite a b c d) : Opposite a b d c := by
  unfold Opposite at *; grind

/-- Disjoint developments choose opposite sides at every designated hinge. -/
theorem hingeOpposite_of_disjoint (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (q : Nat → Triangle K) (htree : TreeGlued F parent left right q)
    (hedge : ∀ i, 0<i → i<F → left i≠right i)
    (hnd : ∀ i, i<F → Nondegenerate (q i)) (hdis : PairwiseDisjoint F q) :
    HingeOpposite F parent left right q := by
  intro i hi0 hi
  obtain ⟨hp, ha, hb⟩ := htree i hi0 hi
  have hpF : parent i<F := by omega
  have hn := hingeView_nondegenerate (q (parent i)) (left i) (right i) (hedge i hi0 hi) (hnd _ hpF)
  have hd := hingeView_disjoint (q (parent i)) (q i) (left i) (right i) (hedge i hi0 hi)
    (hdis (parent i) i hpF hi (by omega))
  have hci : orient (q i).a (q i).b (q i).c≠0 := hnd i hi
  have hη : (⟨(q i).a, (q i).b, (q i).c⟩ : Triangle K)=q i := by cases q i; rfl
  apply disjoint_shared_edge_opposite
  · simpa only [Nondegenerate, hingeView, ha, hb] using hn
  · exact hci
  · rw [hη]; simpa only [hingeView, ha, hb] using hd

/-- Uniqueness of rooted developments whose children lie opposite their parents. -/
theorem rooted_unique_opp (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (q r : Nat → Triangle K) (data : Nat → MetricData)
    (hroot : q 0=r 0)
    (hqtree : TreeGlued F parent left right q) (hrtree : TreeGlued F parent left right r)
    (hedge : ∀ i, 0<i → i<F → left i≠right i)
    (hqmetric : ∀ i, i<F → Realizes (q i) (data i))
    (hrmetric : ∀ i, i<F → Realizes (r i) (data i))
    (hqnd : ∀ i, i<F → Nondegenerate (q i))
    (hqopp : HingeOpposite F parent left right q) (hropp : HingeOpposite F parent left right r) :
    ∀ i, i<F → q i=r i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hz : i=0
    · subst i; exact hroot
    · have hip : 0<i := by omega
      obtain ⟨hp, ha, hb⟩ := hqtree i hip hi
      obtain ⟨_, ha', hb'⟩ := hrtree i hip hi
      have hpar := ih (parent i) hp (by omega)
      have hae : (q i).a=(r i).a := by rw [ha, ha', hpar]
      have hbe : (q i).b=(r i).b := by rw [hb, hb', hpar]
      have hsq := hqopp i hip hi
      have hsr := hropp i hip hi
      rw [← hpar, ← hae, ← hbe] at hsr
      have hn : orient (q i).a (q i).b (corner (q (parent i)) (remaining (left i) (right i)))≠0 := by
        have hh := hingeView_nondegenerate (q (parent i)) (left i) (right i)
          (hedge i hip hi) (hqnd (parent i) (by omega))
        simpa only [Nondegenerate, hingeView, ha, hb] using hh
      have hu : sq (sub (q i).b (q i).a)≠0 := hinge_length_nonzero _ _ _ hn
      have hcm : dot (sub (q i).b (q i).a) (sub (q i).c (q i).a)=
          dot (sub (q i).b (q i).a) (sub (r i).c (q i).a) ∧
          sq (sub (q i).c (q i).a)=sq (sub (r i).c (q i).a) := by
        have hqm := hqmetric i hi
        have hrm := hrmetric i hi
        unfold Realizes at hqm hrm
        rw [← hae, ← hbe] at hrm
        exact ⟨hqm.2.1.trans hrm.2.1.symm, hqm.2.2.trans hrm.2.2.symm⟩
      have hside : (0<det (sub (q i).b (q i).a) (sub (q i).c (q i).a) ∧
            0<det (sub (q i).b (q i).a) (sub (r i).c (q i).a)) ∨
          (det (sub (q i).b (q i).a) (sub (q i).c (q i).a)<0 ∧
            det (sub (q i).b (q i).a) (sub (r i).c (q i).a)<0) := by
        change (0<orient (q i).a (q i).b (q i).c ∧ 0<orient (q i).a (q i).b (r i).c) ∨
          (orient (q i).a (q i).b (q i).c<0 ∧ orient (q i).a (q i).b (r i).c<0)
        unfold Opposite at hsq hsr
        grind
      have he := same_side_metric_unique (sub (q i).b (q i).a) (sub (q i).c (q i).a)
        (sub (r i).c (q i).a) hu hcm.1 hcm.2 hside
      have hce : (q i).c=(r i).c := by
        apply Prod.ext <;> unfold sub at he <;> grind
      cases hqi : q i
      cases hri : r i
      simp_all

/-- One disjoint development makes every opposite-sided development of the same data disjoint. -/
theorem disjoint_transfer (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (q r : Nat → Triangle K) (data : Nat → MetricData)
    (hqtree : TreeGlued F parent left right q) (hrtree : TreeGlued F parent left right r)
    (hedge : ∀ i, 0<i → i<F → left i≠right i)
    (hvalid : ∀ i, i<F → ValidMetric (data i))
    (hdelta : ∀ i, i<F → (data i).delta≠0)
    (hqmetric : ∀ i, i<F → Realizes (q i) (data i))
    (hrmetric : ∀ i, i<F → Realizes (r i) (data i))
    (hqopp : HingeOpposite F parent left right q) (hrdis : PairwiseDisjoint F r) :
    PairwiseDisjoint F q := by
  by_cases hF : F=0
  · intro i j hi _ _ _; omega
  have hF : 0<F := by omega
  have hnq : ∀ i, i<F → Nondegenerate (q i) := fun i hi =>
    metric_nondegenerate (q i) (data i) (hvalid i hi) (hdelta i hi) (hqmetric i hi)
  have hnr : ∀ i, i<F → Nondegenerate (r i) := fun i hi =>
    metric_nondegenerate (r i) (data i) (hvalid i hi) (hdelta i hi) (hrmetric i hi)
  have hg : RootGram (r 0) (q 0) := by
    obtain ⟨hsq, hpq, htq⟩ := hqmetric 0 hF
    obtain ⟨hsr, hpr, htr⟩ := hrmetric 0 hF
    exact ⟨hsq.trans hsr.symm, hpq.trans hpr.symm, htq.trans htr.symm⟩
  let r' := fun i => mapTriangle (normalize (r 0) (q 0)) (r i)
  have hmr : ∀ i, i<F → Realizes (r' i) (data i) := fun i hi =>
    realizes_normalize _ _ _ _ (hnr 0 hF) hg (hrmetric i hi)
  have hnr' : ∀ i, i<F → Nondegenerate (r' i) := fun i hi =>
    metric_nondegenerate (r' i) (data i) (hvalid i hi) (hdelta i hi) (hmr i hi)
  have hdr' : PairwiseDisjoint F r' := by
    intro i j hi hj hij
    exact (normalize_disjoint _ _ _ _ (hnr 0 hF) hg).mpr (hrdis i j hi hj hij)
  have htr' : TreeGlued F parent left right r' := tree_map F parent left right r _ hrtree
  have hopp' := hingeOpposite_of_disjoint F parent left right r' htr' hedge hnr' hdr'
  have heq := rooted_unique_opp F parent left right q r' data
    (normalize_root (r 0) (q 0) (hnr 0 hF) hg).symm hqtree htr' hedge hqmetric hmr hnq hqopp hopp'
  intro i j hi hj hij
  rw [heq i hi, heq j hj]
  exact hdr' i j hi hj hij

/-- **Accepted inputs: every unfolding is pairwise disjoint.** -/
theorem disjoint_of_check (input : Input) (h : DeterministicTreeChecker.check input=true)
    (q : Nat → Triangle K) (hu : Unfolding input q) : PairwiseDisjoint input.length q := by
  obtain ⟨hv, ht, hm, hl⟩ := (check_decompose input).mp h
  obtain ⟨hqt, hqm, hqo⟩ := hu
  have harea := fun i hi => (hv.2.1 i hi).2
  apply disjoint_transfer input.length (DeterministicTreeChecker.parent input)
    (DeterministicTreeChecker.left input) (DeterministicTreeChecker.right input) q
    (fun i => liftTriangle (K:=K) (candidate input i))
    (fun i => spatialData (face input i) (area input i)) hqt (tree_lift input _ ht)
    (fun i hi hF => (hv.2.2 i hi hF).2.1)
    (fun i hi => spatialData_valid _ _ (harea i hi))
    (fun i hi => (harea i hi).1)
    (fun i hi => develops_realizes _ _ _ (hqm i hi))
    (fun i hi => develops_realizes _ _ _ ((develops_lift (K:=K) _ _).mpr (hm i hi)))
    hqo ((rational_layout_certificate (K:=K) input.length _).mp hl).2

/-- **An overlap in any unfolding makes the deterministic checker reject.** -/
theorem check_false_of_overlap (input : Input) (q : Nat → Triangle K) (hu : Unfolding input q)
    (hov : OverlapWitness input.length q) : DeterministicTreeChecker.check input=false := by
  cases hc : DeterministicTreeChecker.check input
  · rfl
  · obtain ⟨i, j, p, hi, hj, hij, hpi, hpj⟩ := hov
    exact False.elim (disjoint_of_check input hc q hu i j hi hj hij p ⟨hpi, hpj⟩)

/-! ### The labeled-mask adapter -/

theorem index_remaining (o : Order) (l r : Fin 3) (h : l≠r) :
    o.index (remaining l r)=remaining (o.index l) (o.index r) := by
  cases o <;> rcases fin3_cases l with rfl | rfl | rfl <;> rcases fin3_cases r with rfl | rfl | rfl <;>
    first | exact False.elim (h rfl) | decide

theorem third_remaining (o : Order) : o.third=remaining o.first o.second := by
  cases o <;> decide

theorem index_two (o : Order) : o.index 2=o.third := rfl

/-- The derived traversal order turns a mask unfolding into an unfolding of the checker records. -/
theorem ordered_unfolding (m : Mesh) (mask : List Bool) (r : List Visit)
    (hm : MeshValid m) (hr : RouteValid m mask r) (q : Nat → Triangle K) (hu : MaskUnfolding m mask q) :
    Unfolding (records m r) (orderedLayout r q) := by
  obtain ⟨hg, hdev, hopp⟩ := hu
  have hr' := hr
  obtain ⟨hlen, hsize, hpos, hroot, horder, hcount, hinv, hfor, hlink, hcover⟩ := hr'
  refine ⟨(maskGlued_iff_tree m mask r hr q).mp hg, ?_, ?_⟩
  · intro i hi
    have hil : i<r.length := by simpa using hi
    rw [face_record m r i hil]
    exact develops_permute _ _ _ (hdev _ (hinv i hil).1)
  · intro i hi0 hi
    have hil : i<r.length := by simpa using hi
    obtain ⟨hp, he, hbit, hc⟩ := hlink i hi0 hil
    have hpl : (visitAt r i).parent<r.length := by omega
    rw [parent_record m r i hil, left_record m r i hil, right_record m r i hil]
    have hev := hm.2.2 _ he
    have hglue := hg _ he hbit
    have hop := hopp _ he hbit
    have hlr : (edgeAt m (visitAt r i).edge).left0≠(edgeAt m (visitAt r i).edge).right0 := hev.2.2.2.1
    have hlr1 : (edgeAt m (visitAt r i).edge).left1≠(edgeAt m (visitAt r i).edge).right1 := hev.2.2.2.2.1
    unfold orderedLayout
    show Opposite (corner (q (visitAt r i).source) (visitAt r i).order.first)
      (corner (q (visitAt r i).source) (visitAt r i).order.second)
      (corner (permute (visitAt r (visitAt r i).parent).order (q (visitAt r (visitAt r i).parent).source))
        (remaining (visitAt r i).left (visitAt r i).right))
      (corner (q (visitAt r i).source) (visitAt r i).order.third)
    rw [corner_permute]
    rcases hc with ⟨hf0, hf1, hpa, hpb, hva, hvb⟩ | ⟨hf1, hf0, hpa, hpb, hva, hvb⟩
    · have hvl : (visitAt r i).left≠(visitAt r i).right := by
        intro hz; exact hlr (hpa.symm.trans ((congrArg _ hz).trans hpb))
      rw [index_remaining _ _ _ hvl, hpa, hpb, hva, hvb, third_remaining, hva, hvb, ← hf0, ← hf1]
      rw [← hglue.1, ← hglue.2]
      exact hop
    · have hvl : (visitAt r i).left≠(visitAt r i).right := by
        intro hz; exact hlr1 (hpa.symm.trans ((congrArg _ hz).trans hpb))
      rw [index_remaining _ _ _ hvl, hpa, hpb, hva, hvb, third_remaining, hva, hvb, ← hf0, ← hf1]
      exact opposite_symm _ _ _ _ hop

/-- **Accepted masks: every mask unfolding is pairwise disjoint (original numbering).** -/
theorem mask_disjoint_of_check (m : Mesh) (mask : List Bool) (h : MaskAdapter.check m mask=true)
    (q : Nat → Triangle K) (hu : MaskUnfolding m mask q) : PairwiseDisjoint m.faces.length q := by
  simp only [MaskAdapter.check, Bool.and_eq_true, checkMesh_correct, checkRoute_correct] at h
  obtain ⟨⟨hm, hr⟩, hc⟩ := h
  have hd := disjoint_of_check _ hc _ (ordered_unfolding m mask _ hm hr q hu)
  have hr' := hr
  obtain ⟨hlen, hsize, hpos, hroot, horder, hcount, hinv, hfor, hlink, hcover⟩ := hr'
  intro f g hf hg hfg
  obtain ⟨hfi, hfs⟩ := hfor f hf
  obtain ⟨hgi, hgs⟩ := hfor g hg
  have hij : sourceToOrder (traversal m mask) f≠sourceToOrder (traversal m mask) g := by
    intro he; exact hfg (route_inverse_injective m mask _ hr f g hf hg he)
  have hh := hd _ _ (by simpa using hfi) (by simpa using hgi) hij
  unfold orderedLayout at hh
  rw [hfs, hgs] at hh
  exact (disjoint_permute _ _ _ _).mp hh

/-- **An overlap in any mask unfolding makes `MaskAdapter.check` reject.** -/
theorem mask_check_false_of_overlap (m : Mesh) (mask : List Bool) (q : Nat → Triangle K)
    (hu : MaskUnfolding m mask q) (hov : OverlapWitness m.faces.length q) :
    MaskAdapter.check m mask=false := by
  cases hc : MaskAdapter.check m mask
  · rfl
  · obtain ⟨i, j, p, hi, hj, hij, hpi, hpj⟩ := hov
    exact False.elim (mask_disjoint_of_check m mask hc q hu i j hi hj hij p ⟨hpi, hpj⟩)

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- Overlap witnesses pull back along injective combination-preserving maps. -/
theorem overlap_of_map (F : Nat) (f : Point K → Point K) (hf : PreservesCombinations f)
    (hinj : ∀ x y : Point K, f x=f y → x=y)
    (q : Nat → Triangle K) (h : OverlapWitness F (fun i => mapTriangle f (q i))) : OverlapWitness F q := by
  obtain ⟨i, j, p, hi, hj, hij, hpi, hpj⟩ := h
  obtain ⟨x, hx, hxp⟩ := (interior_map f hf (q i) p).mp hpi
  obtain ⟨y, hy, hyp⟩ := (interior_map f hf (q j) p).mp hpj
  have hxy := hinj x y (hxp.trans hyp.symm)
  subst hxy
  exact ⟨i, j, x, hi, hj, hij, hx, hy⟩

end ConvexUnfolding.SectionI.TheoremT
