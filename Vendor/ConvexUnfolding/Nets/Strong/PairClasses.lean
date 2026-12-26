module

public import ConvexUnfolding.Nets.Strong.HingeContact
public import ConvexUnfolding.Nets.Strong.AsmMatch
public import ConvexUnfolding.Nets.Strong.StrongForward

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A partition of the face pairs of a forward mask; `StrongForwardSpec` for the body reduced to two classes

Module `ConvexUnfolding.Nets.Strong.PairClasses`,
namespace `ConvexUnfolding.SectionI.Strong.PairClasses`.

Proved:

* the classes of an ordered pair `f ≠ g` of faces for a mask `M`:
  - `SameAsm N e f g`: both faces lie in one assembly of `Ext.asmData N e` (class 1);
  - `Hinge m M f g`: a retained edge joins them;
  - `VertexGlued m M f g`: not a hinge, and exactly one corner of `f` is union-find glued to `g`
    (the fan pairs of a wedge, and every other pair glued at one vertex);
  - `Unglued m M f g`: not a hinge, and no corner glued (classes 2/3 of the prose);
* **`classify`**: under `MeshValid`, `RouteValid`, `EdgeTwoFaces`, `CornersDistinct`, every pair is a
  hinge, vertex-glued or unglued (the last two are disjoint and exclude `Hinge` by definition);
  `body_classify` for the body under `TheoremVSpec`;
* **`strongForwardContact_body`**: for the body (`mesh x = meshOf (Con.bodyData H x)`),
  SL3's `StrongForwardContactSpec` follows from EXT's `h1`, `hasm`, the contract's `hParse`, FIB's
  weak `UbForwardSpec`, `TheoremVSpec`, and the two remaining class statements
  `VertexContactSpec` and `UngluedContactSpec` (closed contact of vertex-glued and unglued pairs
  that are not in one assembly, for every development of every forward mask). Class 1 is discharged
  by `class1_forward` with `asmMatch_body`; hinge pairs by `body_hinge_contact`;
* **`strongForward_body`**: SL2's `Hyp.StrongForwardSpec` for the body from the same inputs.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Strong.PairClasses

open Complexity
open ConvexUnfolding.SectionH.Reduction.Geometry
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionI.Strong.ClosedContact (ContactGlued)
open ConvexUnfolding.SectionI.Strong.MeshGlue (meshGlueB)
open ConvexUnfolding.SectionI.Strong.LemmaP (EdgeTwoFaces CornersDistinct)
open ConvexUnfolding.SectionI.Strong.NGForward (fwd)

/-! ### The classes -/

def Hinge (m : Mesh) (M : List Bool) (f g : Nat) : Prop :=
  ∃ ei, ei<m.edges.length ∧ M.getD ei false=true ∧
    (((edgeAt m ei).face0=f ∧ (edgeAt m ei).face1=g) ∨ ((edgeAt m ei).face0=g ∧ (edgeAt m ei).face1=f))

def VertexGlued (m : Mesh) (M : List Bool) (f g : Nat) : Prop :=
  ¬ Hinge m M f g ∧ ∃ c : Fin 3, meshGlueB m M f g c.val=true ∧
    ∀ c' : Fin 3, meshGlueB m M f g c'.val=true → c'=c

def Unglued (m : Mesh) (M : List Bool) (f g : Nat) : Prop :=
  ¬ Hinge m M f g ∧ ∀ c : Fin 3, meshGlueB m M f g c.val=false

def SameAsm (N : Nat) (e : List Bool) (f g : Nat) : Prop :=
  ∃ l, Ext.asmData N e=some l ∧ ∃ d, d∈l ∧ f∈d.1 ∧ g∈d.1

/-- **Every pair of distinct faces is a hinge, vertex-glued, or unglued.** -/
theorem classify (m : Mesh) (M : List Bool) (r : List Visit) (hm : MeshValid m)
    (hr : RouteValid m M r) (h2f : EdgeTwoFaces m) (hcd : CornersDistinct m)
    (f g : Nat) (hf : f<m.faces.length) (hg : g<m.faces.length) (hfg : f≠g) :
    Hinge m M f g ∨ VertexGlued m M f g ∨ Unglued m M f g := by
  by_cases hh : Hinge m M f g
  · exact Or.inl hh
  · right
    by_cases hc : ∃ c : Fin 3, meshGlueB m M f g c.val=true
    · obtain ⟨c, hc⟩ := hc
      refine Or.inl ⟨hh, c, hc, fun c' hc' => ?_⟩
      exact GluedPart.glue_nonhinge m M r hm hr h2f hcd f g hf hg hfg
        (fun ei he hb h => hh ⟨ei, he, hb, h⟩) c' c hc' hc
    · refine Or.inr ⟨hh, fun c => ?_⟩
      cases h : meshGlueB m M f g c.val
      · rfl
      · exact absurd ⟨c, h⟩ hc

theorem body_classify (H : W → Nat) (hV : TheoremVSpec (Con.bodyData H)) (x : W)
    (src : BinarySource.Source) (hp : BinarySource.parse x=some src) (M : List Bool)
    (hr : RouteValid (meshOf (Con.bodyData H x)) M (traversal (meshOf (Con.bodyData H x)) M))
    (f g : Nat) (hf : f<(meshOf (Con.bodyData H x)).faces.length)
    (hg : g<(meshOf (Con.bodyData H x)).faces.length) (hfg : f≠g) :
    Hinge (meshOf (Con.bodyData H x)) M f g ∨ VertexGlued (meshOf (Con.bodyData H x)) M f g ∨
      Unglued (meshOf (Con.bodyData H x)) M f g :=
  classify _ M _ (BodyFacets.body_valid H hV x src hp) hr (BodyFacets.body_edgeTwo H hV x src hp)
    (BodyCorners.body_cornersDistinct H hV x src hp) f g hf hg hfg

/-! ### The two remaining class statements -/

/-- Closed contact for every pair of class `P` not inside one assembly, for every development of every
forward mask of an accepted exterior. -/
def ClassContactSpec (P : Mesh → List Bool → Nat → Nat → Prop) (mesh : W → Mesh) (extWS : W → W) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀e σ β : W, extAccOf extWS x e=true →
    σ.length=3*(BinarySource.compileSource src).triples →
    SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
    β.length=(BinarySource.compileSource src).triples →
    ∀ q : Nat → Triangle Rat, MaskGlued (mesh x) (fwd mesh x e σ β) q →
      (∀ f, f<(mesh x).faces.length → Develops (q f) (faceAt (mesh x) f).triangle) →
      PairwiseDisjoint (mesh x).faces.length q →
      ∀ f g, f<(mesh x).faces.length → g<(mesh x).faces.length → f≠g → ¬ SameAsm (srcN x) e f g →
        P (mesh x) (fwd mesh x e σ β) f g →
        ContactGlued (q f) (q g) (fun c => meshGlueB (mesh x) (fwd mesh x e σ β) f g c.val)

abbrev VertexContactSpec := ClassContactSpec VertexGlued
abbrev UngluedContactSpec := ClassContactSpec Unglued

/-- **`StrongForwardContactSpec` for the body from the vertex-glued and unglued classes.** -/
theorem strongForwardContact_body (H : W → Nat) (hV : TheoremVSpec (Con.bodyData H))
    (x1 : W → W → Bool) (x1W asmW bodyW : W → W)
    (h1 : ∀ x e, (x1W (pairWords x e)).headD false=x1 x e)
    (hasm : ∀ x e, asmW (pairWords x e)=Ext.asmWordOf (Ext.asmData (srcN x) e))
    (hParse : ∀x src, BinarySource.parse x=some src →
      BinaryTarget.parseMesh (bodyW x)=some (meshOf (Con.bodyData H x)))
    (hUbF : ConvexUnfolding.SectionI.Fib.UbForwardSpec (fun x => meshOf (Con.bodyData H x))
      (Ext.extWOfP x1W (Ext.x2WOf asmW) bodyW))
    (hVx : VertexContactSpec (fun x => meshOf (Con.bodyData H x)) (Exterior.extWSOf x1W asmW bodyW))
    (hUn : UngluedContactSpec (fun x => meshOf (Con.bodyData H x)) (Exterior.extWSOf x1W asmW bodyW)) :
    StrongForward.StrongForwardContactSpec (fun x => meshOf (Con.bodyData H x))
      (Exterior.extWSOf x1W asmW bodyW) := by
  intro x src hp e σ β he hσ hT hβ
  have hw := hUbF x src hp e σ β (Exterior.extAccOf_strong_weak x1W asmW bodyW hasm x e he) hσ hT hβ
  obtain ⟨_, hr, q, hg, hd, hpd⟩ := (check_correct (K:=Rat) _ _).mp hw
  refine ⟨q, hg, hd, hpd, fun f g hf hg' hfg => ?_⟩
  by_cases hs : SameAsm (srcN x) e f g
  · obtain ⟨l, hl, d, hdl, hfd, hgd⟩ := hs
    have hc := StrongForward.class1_forward (fun x => meshOf (Con.bodyData H x)) x1 x1W asmW bodyW h1 hasm
      hParse (AsmMatch.asmMatch_body H hV) x src hp e σ β he hσ hT hβ hw q hg hd hpd l hl d hdl
      (d.1.idxOf f) (d.1.idxOf g) (List.idxOf_lt_length_of_mem hfd) (List.idxOf_lt_length_of_mem hgd)
      (fun h => hfg (by
        have e1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hfd)
        have e2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hgd)
        simp only [h] at e1
        exact e1.symm.trans e2))
    have gf : d.1.getD (d.1.idxOf f) 0=f := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hfd)]
      exact List.getElem_idxOf _
    have gg : d.1.getD (d.1.idxOf g) 0=g := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hgd)]
      exact List.getElem_idxOf _
    rw [gf, gg] at hc
    exact hc
  · rcases body_classify H hV x src hp _ hr f g hf hg' hfg with hh|hh|hh
    · exact HingeContact.body_hinge_contact H hV x src hp _ q hg hd hpd f g hh
    · exact hVx x src hp e σ β he hσ hT hβ q hg hd hpd f g hf hg' hfg hs hh
    · exact hUn x src hp e σ β he hσ hT hβ q hg hd hpd f g hf hg' hfg hs hh

/-- **SL2's `StrongForwardSpec` for the body** from the two remaining class statements. -/
theorem strongForward_body (H : W → Nat) (hV : TheoremVSpec (Con.bodyData H))
    (x1 : W → W → Bool) (x1W asmW bodyW : W → W)
    (h1 : ∀ x e, (x1W (pairWords x e)).headD false=x1 x e)
    (hasm : ∀ x e, asmW (pairWords x e)=Ext.asmWordOf (Ext.asmData (srcN x) e))
    (hParse : ∀x src, BinarySource.parse x=some src →
      BinaryTarget.parseMesh (bodyW x)=some (meshOf (Con.bodyData H x)))
    (hUbF : ConvexUnfolding.SectionI.Fib.UbForwardSpec (fun x => meshOf (Con.bodyData H x))
      (Ext.extWOfP x1W (Ext.x2WOf asmW) bodyW))
    (hVx : VertexContactSpec (fun x => meshOf (Con.bodyData H x)) (Exterior.extWSOf x1W asmW bodyW))
    (hUn : UngluedContactSpec (fun x => meshOf (Con.bodyData H x)) (Exterior.extWSOf x1W asmW bodyW)) :
    Hyp.StrongForwardSpec (fun x => meshOf (Con.bodyData H x)) (Exterior.extWSOf x1W asmW bodyW) :=
  StrongForward.strongForward_of_contact _ x1W asmW bodyW hasm hUbF
    (strongForwardContact_body H hV x1 x1W asmW bodyW h1 hasm hParse hUbF hVx hUn)

end ConvexUnfolding.SectionI.Strong.PairClasses
