module

public import ConvexUnfolding.Nets.Validation.BitsSchedule

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# (G) interface: from `signedSide` rows to strict supports

Module `ConvexUnfolding.Nets.Validation.SignedSide`.

**What is proved.**
* `strictTri_of_signedSide`: the `signedSide`-to-`ori` translation. Let a facet have
  non-collinear corners at the labels `a b c`, and let its stored normal give `signedSide ≤ 0`
  at every vertex with equality exactly at the corners (equality at incidence). If the vertex map
  is injective, then `StrictTri vs a b c` holds. The identity used is
  `|n|²·ori = det(e1,e2,n)·signedSide`, valid since `n ⊥ e1, e2`.
* `theoremV_of_signedSide`: `TheoremVSpec (Con.bodyData H)` for every `H`, from two hypotheses:
  injectivity of `refPoint o` on `v < 901+N`, and, for every constructed face, a reference facet
  with these properties.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Val

open ConvexUnfolding.RationalArea ConvexUnfolding.BinaryTarget

theorem normal_identity (e1 e2 n w : Q3) :
    sq3 n*det3 e1 e2 w-det3 e1 e2 n*dot3 n w=dot3 e1 n*det3 n e2 w-dot3 e2 n*det3 n e1 w := by
  unfold sq3 det3 dot3 cross3; grind

/-- **`signedSide` to `ori`.** Let `F` be a reference facet whose corners are the points at
labels `a b c` (non-collinear), whose stored normal gives `signedSide F p ≤ 0` at every vertex
with equality exactly at the corners, and let the vertex map be injective. Then the plane
through `a b c` strictly supports the other vertices (`StrictTri`). -/
theorem strictTri_of_signedSide (vs : List Q3) (a b c : Nat) (ha : a<vs.length) (hb : b<vs.length)
    (hc : c<vs.length) (F : SectionC.PointwiseStellarAlgebra.Facet)
    (h0 : F.p0=pointAt vs a) (h1 : F.p1=pointAt vs b) (h2 : F.p2=pointAt vs c)
    (hnc : sq3 (cross3 (sub3 (pointAt vs b) (pointAt vs a)) (sub3 (pointAt vs c) (pointAt vs a)))≠0)
    (hsup : ∀ x, x<vs.length → SectionD.SourceFanReferenceSupport.signedSide F (pointAt vs x)≤0 ∧
      (SectionD.SourceFanReferenceSupport.signedSide F (pointAt vs x)=0 ↔
        pointAt vs x=F.p0 ∨ pointAt vs x=F.p1 ∨ pointAt vs x=F.p2))
    (hinj : ∀ x y, x<vs.length → y<vs.length → pointAt vs x=pointAt vs y → x=y)
    (hoff : ∃ y, y<vs.length ∧ y≠a ∧ y≠b ∧ y≠c) : StrictTri vs a b c := by
  let e1 := sub3 (pointAt vs b) (pointAt vs a)
  let e2 := sub3 (pointAt vs c) (pointAt vs a)
  let n := F.normal
  have side : ∀ x, x<vs.length →
      SectionD.SourceFanReferenceSupport.signedSide F (pointAt vs x)=dot3 n (sub3 (pointAt vs x) (pointAt vs a)) := by
    intro x _
    unfold SectionD.SourceFanReferenceSupport.signedSide
    rw [h0,dot3_symm]
  have hz : ∀ x, x<vs.length → (x=a ∨ x=b ∨ x=c) → dot3 n (sub3 (pointAt vs x) (pointAt vs a))=0 := by
    intro x hx hx'
    rw [←side x hx]
    apply ((hsup x hx).2).mpr
    rcases hx' with rfl | rfl | rfl
    · exact Or.inl h0.symm
    · exact Or.inr (Or.inl h1.symm)
    · exact Or.inr (Or.inr h2.symm)
  have hneg : ∀ x, x<vs.length → x≠a → x≠b → x≠c → dot3 n (sub3 (pointAt vs x) (pointAt vs a))<0 := by
    intro x hx h1' h2' h3'
    rw [←side x hx]
    have hle := (hsup x hx).1
    have hne : SectionD.SourceFanReferenceSupport.signedSide F (pointAt vs x)≠0 := by
      intro e
      rcases ((hsup x hx).2).mp e with e | e | e
      · exact h1' (hinj _ _ hx ha (e.trans h0))
      · exact h2' (hinj _ _ hx hb (e.trans h1))
      · exact h3' (hinj _ _ hx hc (e.trans h2))
    grind
  have he1 : dot3 e1 n=0 := by rw [dot3_symm]; exact hz b hb (Or.inr (Or.inl rfl))
  have he2 : dot3 e2 n=0 := by rw [dot3_symm]; exact hz c hc (Or.inr (Or.inr rfl))
  have key : ∀ w, sq3 n*det3 e1 e2 w=det3 e1 e2 n*dot3 n w := by
    intro w; have := normal_identity e1 e2 n w; rw [he1,he2] at this; grind
  obtain ⟨y,hy,hya,hyb,hyc⟩ := hoff
  have hny := hneg y hy hya hyb hyc
  have hn0 : sq3 n≠0 := by
    intro h; obtain ⟨a1,a2,a3⟩ := sq3_zero h
    have : dot3 n (sub3 (pointAt vs y) (pointAt vs a))=0 := by unfold dot3; rw [a1,a2,a3]; grind
    grind
  have hnpos : 0<sq3 n := by
    have := rational_square_nonneg n.x; have := rational_square_nonneg n.y; have := rational_square_nonneg n.z
    unfold sq3 dot3 at hn0 ⊢; grind
  have hmu : det3 e1 e2 n≠0 := by
    intro hm
    have k := key (cross3 e1 e2)
    rw [hm] at k
    have : det3 e1 e2 (cross3 e1 e2)=sq3 (cross3 e1 e2) := by unfold det3 sq3; rfl
    rw [this] at k
    have : sq3 n*sq3 (cross3 e1 e2)=0 := by rw [k]; grind
    have : sq3 (cross3 e1 e2)=0 := by grind
    exact hnc this
  unfold StrictTri ori orient
  have htri : det3 e1 e2 n<0 ∨ 0<det3 e1 e2 n := by
    by_cases h : det3 e1 e2 n<0
    · exact Or.inl h
    · right; grind
  rcases htri with hm | hm
  · left
    intro x hx h1' h2' h3'
    have k := key (sub3 (pointAt vs x) (pointAt vs a))
    have q := Rat.mul_pos (show 0 < -det3 e1 e2 n by grind) (show 0 < -dot3 n (sub3 (pointAt vs x) (pointAt vs a)) by
      have := hneg x hx h1' h2' h3'; grind)
    apply Classical.byContradiction; intro hc'
    have := Rat.mul_le_mul_of_nonneg_left (show det3 e1 e2 (sub3 (pointAt vs x) (pointAt vs a))≤0 by grind)
      (Rat.le_of_lt hnpos)
    grind
  · right
    intro x hx h1' h2' h3'
    have k := key (sub3 (pointAt vs x) (pointAt vs a))
    have q := Rat.mul_pos hm (show 0 < -dot3 n (sub3 (pointAt vs x) (pointAt vs a)) by
      have := hneg x hx h1' h2' h3'; grind)
    apply Classical.byContradiction; intro hc'
    have := Rat.mul_le_mul_of_nonneg_left (show 0≤det3 e1 e2 (sub3 (pointAt vs x) (pointAt vs a)) by grind)
      (Rat.le_of_lt hnpos)
    grind

/-- **Theorem V reduced to the reference rows in F's form** (for every `H`). It suffices that,
on every valid word, the reference vertex map `v ↦ refPoint o v` is injective on
`v < 901 + N`, and every constructed face `f` has a reference facet `F` with
* its corners at the labels of `f`, non-collinear;
* `signedSide F ≤ 0` at every vertex, with equality exactly at its corners.

This is the form of F's `FixedSupports`, the source support and F's
`fixed_source_cross_supports`, once they are transported to `refList o`. -/
theorem theoremV_of_signedSide (H : Interface.W → Nat)
    (hinj : ∀ x src o, BinarySource.parse x=some src → Con.reference H x=some o →
      ∀ v w, v<Con.vertexCount o → w<Con.vertexCount o → Con.refPoint o v=Con.refPoint o w → v=w)
    (hrow : ∀ x src o, BinarySource.parse x=some src → Con.reference H x=some o →
      ∀ f, f∈(Con.physicalBody H x).faces.map Prod.fst →
      ∃ F : SectionC.PointwiseStellarAlgebra.Facet,
        F.p0=Con.refPoint o f.a ∧ F.p1=Con.refPoint o f.b ∧ F.p2=Con.refPoint o f.c ∧
        sq3 (cross3 (sub3 (Con.refPoint o f.b) (Con.refPoint o f.a))
          (sub3 (Con.refPoint o f.c) (Con.refPoint o f.a)))≠0 ∧
        ∀ v, v<Con.vertexCount o → SectionD.SourceFanReferenceSupport.signedSide F (Con.refPoint o v)≤0 ∧
          (SectionD.SourceFanReferenceSupport.signedSide F (Con.refPoint o v)=0 ↔
            Con.refPoint o v=F.p0 ∨ Con.refPoint o v=F.p1 ∨ Con.refPoint o v=F.p2)) :
    Interface.TheoremVSpec (Con.bodyData H) := by
  apply theoremV_of_strict H
  intro x src o hx hr f hf
  have hlen := refList_length H x src hx o hr
  have hcount : Con.vertexCount o=901+Interface.srcN x := by rw [←hlen,refList_len]
  obtain ⟨h1,h2,h3⟩ := FL_sorted _ (srcN_pos x src hx) f ((faces_perm H x src hx).mem_iff.mp hf)
  obtain ⟨F,e0,e1,e2,hnc,hsup⟩ := hrow x src o hx hr f hf
  have pt : ∀ v, v<(refList o).length → pointAt (refList o) v=Con.refPoint o v := fun v hv =>
    refList_pt o v (by rw [refList_len] at hv; exact hv)
  have la : f.a<(refList o).length := by omega
  have lb : f.b<(refList o).length := by omega
  have lc : f.c<(refList o).length := by omega
  apply strictTri_of_signedSide (refList o) f.a f.b f.c la lb lc F
    (by rw [pt _ la]; exact e0) (by rw [pt _ lb]; exact e1) (by rw [pt _ lc]; exact e2)
    (by rw [pt _ la,pt _ lb,pt _ lc]; exact hnc)
  · intro v hv; rw [pt v hv]; exact hsup v (by rw [refList_len] at hv; exact hv)
  · intro v w hv hw e
    rw [pt v hv,pt w hw] at e
    exact hinj x src o hx hr v w (by rw [refList_len] at hv; exact hv) (by rw [refList_len] at hw; exact hw) e
  · exact exists_off_face _ _ _ _ (by omega)

end ConvexUnfolding.SectionI.Val
