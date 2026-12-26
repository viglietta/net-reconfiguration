module

public import ConvexUnfolding.Nets.Canonical.WSelectedLayout
public import ConvexUnfolding.Nets.Canonical.WStepStrain

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Physical canonical fields in the signed W recurrence

The rigid motion comes from the actual root triangle of each assembly.
After its inverse linear map and the integer-coordinate dilation, the field
on every original table face differs from the computed W field by one
complex affine map common to the whole assembly.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.AffineNormalization
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.BindData
open ConvexUnfolding.SectionJ.Development

noncomputable section

def wFiniteCorner (n : Nat) : Fin 3 := ⟨n%3,Nat.mod_lt _ (by decide)⟩

theorem w_finite_corner (i : Fin 3) : wFiniteCorner i.val=i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private theorem w_unscale (D : Rat) (hD : D≠0) (v : Point Rat) : smul D (smul (1/D) v)=v := by
  have hd : D*(1/D)=1 := by grind
  apply Prod.ext <;> unfold smul <;> simp only [] <;> grind

theorem w_raw_corner (fc : Nat → Tri3) (g : Nat) (i : Fin 3) :
    cpt fc g i.val=smul (denB:Rat) (corner (wPhysicalTriangle fc g) i) := by
  rw [w_phys_corner,w_phys_scale,w_unscale _ (by decide +kernel)]

def wSelectedField {x : W} {o : SectionD.BinarySourceAssembly.Output} (d : WSelectedLayout x o)
    (L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat) (g k : Nat) : Point Rat :=
  let r := wRecord x d.part d.loc
  let Q := wPullRecord r d.order L
  wRawField (denB:Rat) (wPhysicalTriangle d.fc d.root) (Q d.root) (U (r g) ((d.order g).inverse.index (wFiniteCorner k)))

private theorem w_selected_strain (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (d : WSelectedLayout x o)
    (L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (hf : FirstOrderField (canonicalInput x d.part).length (DeterministicTreeChecker.parent (canonicalInput x d.part))
      (DeterministicTreeChecker.left (canonicalInput x d.part)) (DeterministicTreeChecker.right (canonicalInput x d.part))
      L (viewHeight x (canonicalA x d.part) (canonicalG x) o) U)
    (g : Nat) (hg : g<d.n)
    (hp : let Q := wPullRecord (wRecord x d.part d.loc) d.order L
      let P := wPhysicalTriangle d.fc
      Q g=mapTriangle (normalize (P d.root) (Q d.root)) (P g)) :
    ∀ k l, k<3 → l<3 → 2*dot (sub (cpt d.fc g l) (cpt d.fc g k))
      (sub (wSelectedField d L U g l) (wSelectedField d L U g k))=
      (wSelectedHeight x o (cid d.fc g l)-wSelectedHeight x o (cid d.fc g k))*
      (wSelectedHeight x o (cid d.fc g l)-wSelectedHeight x o (cid d.fc g k)) := by
  let r := wRecord x d.part d.loc
  let Q := wPullRecord r d.order L
  let P := wPhysicalTriangle d.fc
  let H := fun (i : Fin 3) => wSelectedHeight x o (cid d.fc g i.val)
  let V := fun i => U (r g) ((d.order g).inverse.index i)
  have hsig (i j : Fin 3) : 2*dot (sub (corner (Q g) j) (corner (Q g) i)) (sub (V j) (V i))=
      (H j-H i)*(H j-H i) := by
    have he := hf.2 (r g) (full_view_record_lt x src hx d.part d.isPart _ (d.member g hg))
      ((d.order g).inverse.index i) ((d.order g).inverse.index j)
    have hei := w_selected_record_height x o d.part d.fc d.loc g (d.order g) (d.ordered g hg) i
    have hej := w_selected_record_height x o d.part d.fc d.loc g (d.order g) (d.ordered g hg) j
    simp only [Q,wPullRecord,corner_permute,V,H]
    simpa only [r,Rat.zero_mul,Rat.add_zero,hei,hej] using he
  have hs := normalized_face_strain (P d.root) (Q d.root) (P g) (Q g) hp H V hsig
  intro k l hk hl
  let i : Fin 3 := ⟨k,hk⟩
  let j : Fin 3 := ⟨l,hl⟩
  change 2*dot (sub (cpt d.fc g j.val) (cpt d.fc g i.val))
    (sub (wRawField (denB:Rat) (P d.root) (Q d.root) (V (wFiniteCorner j.val)))
      (wRawField (denB:Rat) (P d.root) (Q d.root) (V (wFiniteCorner i.val))))=(H j-H i)*(H j-H i)
  rw [w_finite_corner,w_finite_corner,w_raw_corner,w_raw_corner]
  unfold wRawField
  rw [w_scale_strain _ (by decide +kernel)]
  exact hs i j

theorem w_selected_gauge (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (d : WSelectedLayout x o)
    (L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (hl : SectionJ.Fib.RefTreeGeometry (canonicalInput x d.part) (viewPoint x (canonicalA x d.part) (canonicalG x) o) L)
    (hf : FirstOrderField (canonicalInput x d.part).length (DeterministicTreeChecker.parent (canonicalInput x d.part))
      (DeterministicTreeChecker.left (canonicalInput x d.part)) (DeterministicTreeChecker.right (canonicalInput x d.part))
      L (viewHeight x (canonicalA x d.part) (canonicalG x) o) U) :
    ∃ α β : Point Rat, ∀ g, g<d.n → ∀ k, k<3 → wSelectedField d L U g k=
      add (fieldAt d.fc d.steps (wSelectedHeight x o) g k) (caff α β (cpt d.fc g k)) := by
  let V := wSelectedField d L U
  have hp := w_layout_placement x src hx o d L U hl hf
  suffices hw : ∃ α β : Point Rat, ∀ g, g∈d.steps.map sG → ∀ k, k<3 →
      V g k=add (fieldAt d.fc d.steps (wSelectedHeight x o) g k) (caff α β (cpt d.fc g k)) by
    obtain ⟨a,b,h⟩ := hw
    exact ⟨a,b,fun g hg => h g (d.covered g hg)⟩
  apply w_gauge_run d.fc (zOf d.fc (wSelectedHeight x o)) d.steps d.root V d.ready d.rootEdge
  intro s hs
  have hz := w_step_nondegenerate d.fc d.depth s (d.control s hs)
  have hh := d.hinges s hs
  have hroot (e : sG s=sF s) : sG s=d.root ∧ sKa s=0 ∧ sKb s=1 := by
    simp only [wListedHinge,e,ite_true,decide_eq_true_eq] at hh
    exact ⟨e.trans hh.1,hh.2⟩
  have hind : sKa s<3 ∧ sKb s<3 ∧ sKa s≠sKb s := by
    by_cases e : sG s=sF s
    · obtain ⟨_,h0,h1⟩ := hroot e
      rw [h0,h1]
      decide
    · simp only [wListedHinge,e,ite_false,decide_eq_true_eq] at hh
      exact ⟨hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1⟩
  obtain ⟨ha,hb,hne⟩ := hind
  refine ⟨ha,hb,hne,hz.1,hroot,?_,w_step_from_strain d.fc (wSelectedHeight x o) s (V (sG s))
    ha hb hne hz.2 (w_selected_strain x src hx o d L U hf _ (d.bounded s hs).1 (hp _ (d.bounded s hs).1))⟩
  intro e
  simp only [wListedHinge,e,ite_false,decide_eq_true_eq] at hh
  obtain ⟨_,_,_,_,_,hc,hd,_,h0,h1,_⟩ := hh
  let a : Fin 3 := ⟨sKa s,ha⟩
  let b : Fin 3 := ⟨sKb s,hb⟩
  let c : Fin 3 := ⟨sFa s,hc⟩
  let q : Fin 3 := ⟨sFb s,hd⟩
  obtain ⟨_,_,h2,h3,_⟩ := w_layout_field_hinge x src hx o d L U hl hf s hs e a b c q rfl rfl rfl rfl
  refine ⟨h0,h1,?_,?_⟩
  · change wSelectedField d L U (sG s) a.val=wSelectedField d L U (sF s) c.val
    simp only [wSelectedField,w_finite_corner,h2]
  · change wSelectedField d L U (sG s) b.val=wSelectedField d L U (sF s) q.val
    simp only [wSelectedField,w_finite_corner,h3]

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_selected_gauge
