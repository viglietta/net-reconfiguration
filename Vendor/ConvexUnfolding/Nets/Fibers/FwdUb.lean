module

public import ConvexUnfolding.Nets.Fibers.FwdUa

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition U(b) on forward masks (T′ cases 1–4, R1*), reduced to lemma-level hypotheses

AMB §7.4 (b): let `e` be accepted, `σ` a padded solution, `β` routing bits, `m = F(σ, β, e)`.
Every unordered pair of distinct faces is of class 1 (same fixed assembly: disjoint by X2),
class 2 (source-free faces in different assemblies: X1 and Lemma 7.2 give a certificate, T
transfers it), or class 3 (Lemmas 7.3, 7.4 and R1* give a certificate, or the two faces lie in
one fan of faces around a vertex joined through retained hinges, which develops without
overlap because the body is convex). Hence `Dev(m)` is pairwise interior-disjoint and
`m ∈ Acc(P)`.

The face classification is a parameter: `asm x f : Option Bool` (`some false` = assembly `A`,
`some true` = assembly `B`, `none` = a strip) and `isSrc x f` (source face). Classes are defined
from it (class 3 is the complement of classes 1, 2), so exhaustiveness is by definition; the
hypotheses must hold for the classification actually used (AMB §7.1 with Lemma 3.8.4: `A` = the
source-free faces of `T_1 ∪ T_2` and the two wide faces, `B` = those of `T_0` and the terminal
face), and they are false for a wrong one, so no content is hidden in the choice.

Named lemma-level hypotheses (exact statements below):
* `KindsOK` — source-free faces lie in an assembly;
* `Class1DisjSpec` — AMB §7.1, class 1 exact (X2 ⇒ same-assembly pairs disjoint in `Dev(m)`);
* `Lemma72CertSpec` — AMB Lemma 7.2, certificate half (X1 ⇒ certificate for class-2 pairs);
* `Lemma73Spec` — AMB Lemma 7.3 (class-3 pairs without common vertex: type-(s) certificate);
* `Lemma74Spec` — AMB Lemma 7.4 as refereed in P4 §6 (two source faces with a common vertex:
  certificate with rows (7.1)–(7.3), or a fan), with Lemma 6.11 in its proof;
* `R1StarSpec` — P4 Theorem R1* (a source face and a source-free face with a common vertex,
  class 3: certificate through the root with axis `q_L`, `q_R` or `q_0`, or a fan), with
  Lemma 6.11 (Lemma B of P4) in its proof;
* `FanDisjSpec` — faces of one fan around a vertex, joined consecutively through retained hinges,
  have disjoint developed interiors (convexity of the body);
* `FwdA.TFwdSpec` — Corollary T as a parameter (TT's `CorTF`), shared with U(a).

Proved: `pairwise_of_lemmas` (the class split), `geomForward_of_lemmas`, `ubForward_of_lemmas :
… → Fib.UbForwardSpec (meshCon H) extW` for every coefficient height `H`. The global geometric
NP/#P classification is **not** proved here, and none of the named hypotheses is discharged.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.FwdB

open Complexity
open ConvexUnfolding.MachineCounting ConvexUnfolding.CountingBridge
open ConvexUnfolding.CountingSimplePadding
open ConvexUnfolding.SectionG.DoubletClassification ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.Reduction.Geometry
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionI.Fib.FwdC
open ConvexUnfolding.SectionI.Fib.FwdA

/-! ## Pair data -/

/-- Some certificate for `(f, g)`: a line carried by `f` with barycentric admissible weights and
a sign `±1` (AMB Definition 7.1). -/
def CertAny (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (Adm : Wt → Prop) (f g : Nat)
    (ds dr : Rat) : Prop :=
  ∃wa wb s, Bary wa ∧ Bary wb ∧ Adm wa ∧ Adm wb ∧ (s=1 ∨ s=-1) ∧ Cert Lay V f g wa wb s ds dr

/-- The faces `f`, `g` are joined by a retained labelled edge. -/
def Joined (m : MaskAdapter.Mesh) (mask : List Bool) (f g : Nat) : Prop :=
  ∃ei, ei<m.edges.length ∧ mask.getD ei false=true ∧
    (((MaskAdapter.edgeAt m ei).face0=f ∧ (MaskAdapter.edgeAt m ei).face1=g) ∨
      ((MaskAdapter.edgeAt m ei).face0=g ∧ (MaskAdapter.edgeAt m ei).face1=f))

/-- Consecutive faces of the list are joined. -/
def FanChain (m : MaskAdapter.Mesh) (mask : List Bool) : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => Joined m mask a b ∧ FanChain m mask (b :: l)

/-- A spatial point is a corner of a spatial triangle. -/
def SCorner (v : RationalArea.Q3) (t : ConvexUnfolding.SpatialDevelopmentCertificate.SpatialTriangle) : Prop := v=t.a ∨ v=t.b ∨ v=t.c

/-- **A fan**: distinct faces from `f` to `g`, consecutive ones joined by retained hinges, all
containing one spatial vertex `v` of the body. -/
def Fan (m : MaskAdapter.Mesh) (mask : List Bool) (f g : Nat) : Prop :=
  ∃(l : List Nat) (v : RationalArea.Q3), l.head?=some f ∧ l.getLast?=some g ∧ l.Nodup ∧
    FanChain m mask l ∧ ∀h ∈ l, SCorner v (MaskAdapter.faceAt m h).triangle

/-- The two faces have a common spatial vertex. -/
def CommonVertex (m : MaskAdapter.Mesh) (f g : Nat) : Prop :=
  ∃v, SCorner v (MaskAdapter.faceAt m f).triangle ∧ SCorner v (MaskAdapter.faceAt m g).triangle

/-! ## Classes (AMB §7.1) from a face classification -/

/-- Class 1: both faces in the same fixed assembly. -/
def Cls1 (asm : Nat → Option Bool) (f g : Nat) : Prop := ∃b, asm f=some b ∧ asm g=some b

/-- Class 2: source-free faces in different assemblies. -/
def Cls2 (asm : Nat → Option Bool) (isSrc : Nat → Bool) (f g : Nat) : Prop :=
  isSrc f=false ∧ isSrc g=false ∧ ∃b, asm f=some b ∧ asm g=some (!b)

/-- Class 3: every other pair. -/
def Cls3 (asm : Nat → Option Bool) (isSrc : Nat → Bool) (f g : Nat) : Prop :=
  ¬Cls1 asm f g ∧ ¬Cls2 asm isSrc f g

/-! ## The lemma-level hypotheses of U(b) -/

/-- The quantifier prefix shared by all U(b) hypotheses: an accepted exterior, a padded solution,
routing bits and development data of the forward tree. -/
def ForallFwd (mesh : W → MaskAdapter.Mesh) (extW : W → W)
    (P : W → W → MaskAdapter.Mesh → List Bool → (Nat → Triangle Rat) → (Nat → Triangle Rat) →
      (Nat → Fin 3 → Point Rat) → (Wt → Prop) → Prop) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀e σ β : W, extAccOf extW x e=true →
    σ.length=3*(BinarySource.compileSource src).triples →
    SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
    β.length=(BinarySource.compileSource src).triples →
    ∀X Lay V Hgt Adm C Γ, TData (mesh x) (fwd (mesh x) x e σ β) X Lay V Hgt Adm C Γ →
      P x e (mesh x) (fwd (mesh x) x e σ β) X Lay V Adm

/-- The classification is consistent: source-free faces belong to an assembly. -/
def KindsOK (mesh : W → MaskAdapter.Mesh) (asm : W → Nat → Option Bool) (isSrc : W → Nat → Bool) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀f, f<(mesh x).faces.length → isSrc x f=false → asm x f≠none

/-- **Class 1 exact (AMB §7.1), converse direction.** X2 ⇒ two distinct faces of one fixed
assembly have disjoint developed interiors. Route: each assembly is a subtree of `m` (Lemma
3.8.4); `x2` checks its view mesh, i.e. (`MaskAdapter.check_correct`) a disjoint development of
the subtree; two developments of the same tree differ by an isometry (TT `rooted_unique_opp`,
`disjoint_transfer`), and the development of a subtree is the restriction of `Dev(m)`. -/
def Class1DisjSpec (mesh : W → MaskAdapter.Mesh) (extW : W → W) (asm : W → Nat → Option Bool) : Prop :=
  ForallFwd mesh extW fun x e msh _mask X _Lay _V _Adm =>
    Ext.x2 msh (srcN x) e=true → ∀f g, f<msh.faces.length → g<msh.faces.length → f≠g →
      Cls1 (asm x) f g → InteriorsDisjoint (X f) (X g)

/-- **AMB Lemma 7.2, certificate half.** If X1 accepts `e` (so `e` is eligible and the rows at
shared points/edges are positive), every class-2 pair has a certificate (in case (a) of Lemma
5.1 an edge-parallel line of type (s); in case (c) the line through `p` with direction `q_new`;
in case (d) the common edge). Thresholds `ds x = δ_ref`, `dr x = μ_*`. Route: as for
`FwdA.Lemma72RejSpec`, plus `FwdRows.qnew_row` for case (c). -/
def Lemma72CertSpec (mesh : W → MaskAdapter.Mesh) (extW : W → W) (x1 : W → W → Bool)
    (asm : W → Nat → Option Bool) (isSrc : W → Nat → Bool) (ds dr : W → Rat) : Prop :=
  ForallFwd mesh extW fun x e msh _mask _X Lay V Adm =>
    x1 x e=true → ∀f g, f<msh.faces.length → g<msh.faces.length → f≠g → Cls2 (asm x) (isSrc x) f g →
      CertAny Lay V Adm f g (ds x) (dr x) ∨ CertAny Lay V Adm g f (ds x) (dr x)

/-- **AMB Lemma 7.3** (with P4 §6 closed forms): a class-3 pair without common vertex is
strictly separated in the layout by a candidate line, with determinants `≥ 2^(-2·917-2L)/(N²T²)
≥ δ_ref`. Route: F2/F3 (conforming triangulation, rim lines), source coordinates
`A_i = O + (i/(10^6 T 2^L N))((1/2,0) − O)`, denominators `D_all·N·T·2^L` (F9/R8). -/
def Lemma73Spec (mesh : W → MaskAdapter.Mesh) (extW : W → W) (asm : W → Nat → Option Bool)
    (isSrc : W → Nat → Bool) (ds dr : W → Rat) : Prop :=
  ForallFwd mesh extW fun x _e msh _mask _X Lay V Adm =>
    ∀f g, f<msh.faces.length → g<msh.faces.length → f≠g → Cls3 (asm x) (isSrc x) f g →
      ¬CommonVertex msh f g → CertAny Lay V Adm f g (ds x) (dr x) ∨ CertAny Lay V Adm g f (ds x) (dr x)

/-- **AMB Lemma 7.4** (P4 §6): two distinct source faces with a common vertex are in one fan
(case (ii), and case (iv) when no crossed spoke is cut) or have a certificate: case (iii) the
line `LR` of the small triangle `S` of a chain doublet (rows (7.1), (7.2)), case (iv) the line
`X_iA_u` (row (7.3)). Route: Lemma 3.6 (cut edges at sources), Lemma 6.11 (jump across a cut
edge, `Hol.h21_cut`/`cut_holonomy`), `FwdRows.row71/row72/row73`, `Place.lemma48_lean`,
`actual_scanned_curvature_margin`; type-(s) gaps from P4's closed forms. -/
def Lemma74Spec (mesh : W → MaskAdapter.Mesh) (extW : W → W) (isSrc : W → Nat → Bool) (ds dr : W → Rat) :
    Prop :=
  ForallFwd mesh extW fun x _e msh mask _X Lay V Adm =>
    ∀f g, f<msh.faces.length → g<msh.faces.length → f≠g → isSrc x f=true → isSrc x g=true →
      CommonVertex msh f g →
      CertAny Lay V Adm f g (ds x) (dr x) ∨ CertAny Lay V Adm g f (ds x) (dr x) ∨ Fan msh mask f g

/-- **P4 Theorem R1*** (with Lemma 7.3's first sentence): a source face `f` and a source-free
face `g` with a common vertex, of class 3, meet at a root `X_i` (`i ∈ {0,1}`); the walk `W` of
the R1* table crosses no cut edge (fan, case (J)) or the line through `f`'s copy of `X_i` with
axis `q_L`, `q_R` or `q_0` is a certificate (case (C)): non-root gaps `> 2^-268 ≥ δ_ref`, root
row `≥ 2^-1831/T² ≥ μ_*`. Route: Lemmas A, S (fixed star, kernel check), B (= Lemma 6.11,
`FwdRows.walk_sum`), C (jump signs: sources `κ > ν/(2T)`, helpers `κ_z ≥ ρ²·lo_z` (C7), parent
surplus `> η/16`), D (reference sides, closed forms). -/
def R1StarSpec (mesh : W → MaskAdapter.Mesh) (extW : W → W) (asm : W → Nat → Option Bool)
    (isSrc : W → Nat → Bool) (ds dr : W → Rat) : Prop :=
  ForallFwd mesh extW fun x _e msh mask _X Lay V Adm =>
    ∀f g, f<msh.faces.length → g<msh.faces.length → isSrc x f=true → isSrc x g=false →
      Cls3 (asm x) (isSrc x) f g → CommonVertex msh f g →
      CertAny Lay V Adm f g (ds x) (dr x) ∨ CertAny Lay V Adm g f (ds x) (dr x) ∨ Fan msh mask f g

/-- **Fans develop without overlap** (convexity of the body; AMB §7.4 (b)): faces of a fan around
a vertex `v`, joined consecutively through retained hinges, are developed rigidly around `v`
with total angle less than a full turn, so distinct ones have disjoint interiors. -/
def FanDisjSpec (mesh : W → MaskAdapter.Mesh) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀(mask : List Bool) (X : Nat → Triangle Rat),
    MaskUnfolding (mesh x) mask X → ∀f g, f<(mesh x).faces.length → g<(mesh x).faces.length → f≠g →
      Fan (mesh x) mask f g → InteriorsDisjoint (X f) (X g)

/-! ## The class split -/

theorem disj_symm (s t : Triangle Rat) (h : InteriorsDisjoint s t) : InteriorsDisjoint t s :=
  fun p hp => h p ⟨hp.2, hp.1⟩

theorem certAny_disjoint (F : Nat) (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (Adm : Wt → Prop) (C Γ : Rat) (hT : CorTF F X Lay V Adm C Γ) (hAU : ∀w ∈ U3, Adm w)
    (hccw : ∀f, f<F → Counterclockwise (X f) ∧ Counterclockwise (Lay f)) (f g : Nat) (hf : f<F)
    (hg : g<F) (ds dr : Rat) (hC : C<ds) (hΓ : Γ<dr) (h : CertAny Lay V Adm f g ds dr) :
    InteriorsDisjoint (X f) (X g) := by
  obtain ⟨wa, wb, s, hBa, hBb, hAa, hAb, hs, hc⟩ := h
  exact cert_disjoint F X Lay V Adm C Γ hT f g hf hg wa wb hBa hBb hAa hAb hAU s ds dr hs hC hΓ
    (hccw f hf).1 (hccw f hf).2 hc

/-- **The class split of AMB §7.4 (b)**: the development of the forward tree of an accepted
exterior is pairwise interior-disjoint. -/
theorem pairwise_of_lemmas (mesh : W → MaskAdapter.Mesh) (extW : W → W) (x1 : W → W → Bool)
    (bodyW : W → W) (asm : W → Nat → Option Bool) (isSrc : W → Nat → Bool) (ds dr : W → Rat)
    (hE : ExtMeaning extW x1 bodyW) (hP : ParseSpec bodyW mesh) (hK : KindsOK mesh asm isSrc)
    (h1 : Class1DisjSpec mesh extW asm) (h2 : Lemma72CertSpec mesh extW x1 asm isSrc ds dr)
    (h73 : Lemma73Spec mesh extW asm isSrc ds dr) (h74 : Lemma74Spec mesh extW isSrc ds dr)
    (hR1 : R1StarSpec mesh extW asm isSrc ds dr) (hFan : FanDisjSpec mesh)
    (x : W) (src : BinarySource.Source) (hp : BinarySource.parse x=some src) (e σ β : W)
    (he : extAccOf extW x e=true) (hσl : σ.length=3*(BinarySource.compileSource src).triples)
    (hσT : SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target)
    (hβ : β.length=(BinarySource.compileSource src).triples)
    (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (Hgt : Nat → Fin 3 → Rat) (Adm : Wt → Prop)
    (C Γ : Rat) (hD : TData (mesh x) (fwd (mesh x) x e σ β) X Lay V Hgt Adm C Γ) (hC : C<ds x)
    (hΓ : Γ<dr x) :
    RationalTreeDevelopment.PairwiseDisjoint (mesh x).faces.length X := by
  obtain ⟨_, hx1, hx2⟩ := (acc_iff extW x1 bodyW mesh hE hP x src hp e).mp he
  obtain ⟨hu, _, _, _, hTF, hccw, hAU, _⟩ := id hD
  have cd := fun f g hf hg (h : CertAny Lay V Adm f g (ds x) (dr x)) =>
    certAny_disjoint _ X Lay V Adm C Γ hTF hAU hccw f g hf hg (ds x) (dr x) hC hΓ h
  intro f g hf hg hfg
  -- class 1
  by_cases c1 : Cls1 (asm x) f g
  · exact h1 x src hp e σ β he hσl hσT hβ X Lay V Hgt Adm C Γ hD hx2 f g hf hg hfg c1
  by_cases c2 : Cls2 (asm x) (isSrc x) f g
  · rcases h2 x src hp e σ β he hσl hσT hβ X Lay V Hgt Adm C Γ hD hx1 f g hf hg hfg c2 with h | h
    · exact cd f g hf hg h
    · exact disj_symm _ _ (cd g f hg hf h)
  have c3 : Cls3 (asm x) (isSrc x) f g := ⟨c1, c2⟩
  by_cases cv : CommonVertex (mesh x) f g
  · cases hsf : isSrc x f <;> cases hsg : isSrc x g
    · -- both source-free: then class 1 or 2
      exfalso
      have hf' := hK x src hp f hf hsf
      have hg' := hK x src hp g hg hsg
      cases haf : asm x f with
      | none => exact hf' haf
      | some b =>
        cases hag : asm x g with
        | none => exact hg' hag
        | some b' =>
          by_cases hb : b' = b
          · exact c1 ⟨b, haf, by rw [hag, hb]⟩
          · exact c2 ⟨hsf, hsg, b, haf, by rw [hag]; cases b <;> cases b' <;> simp_all⟩
    · -- g source, f source-free: R1* with the roles exchanged
      have c3' : Cls3 (asm x) (isSrc x) g f := by
        refine ⟨fun ⟨b, h1, h2⟩ => c1 ⟨b, h2, h1⟩, fun ⟨h1, h2, b, h3, h4⟩ => c2 ⟨h2, h1, !b, h4, ?_⟩⟩
        rw [h3, Bool.not_not]
      have cv' : CommonVertex (mesh x) g f := by
        obtain ⟨v, h1, h2⟩ := cv; exact ⟨v, h2, h1⟩
      rcases hR1 x src hp e σ β he hσl hσT hβ X Lay V Hgt Adm C Γ hD g f hg hf hsg hsf c3' cv' with
        h | h | h
      · exact disj_symm _ _ (cd g f hg hf h)
      · exact cd f g hf hg h
      · exact disj_symm _ _ (hFan x src hp _ X hu g f hg hf (Ne.symm hfg) h)
    · rcases hR1 x src hp e σ β he hσl hσT hβ X Lay V Hgt Adm C Γ hD f g hf hg hsf hsg c3 cv with
        h | h | h
      · exact cd f g hf hg h
      · exact disj_symm _ _ (cd g f hg hf h)
      · exact hFan x src hp _ X hu f g hf hg hfg h
    · rcases h74 x src hp e σ β he hσl hσT hβ X Lay V Hgt Adm C Γ hD f g hf hg hfg hsf hsg cv with
        h | h | h
      · exact cd f g hf hg h
      · exact disj_symm _ _ (cd g f hg hf h)
      · exact hFan x src hp _ X hu f g hf hg hfg h
  · rcases h73 x src hp e σ β he hσl hσT hβ X Lay V Hgt Adm C Γ hD f g hf hg hfg c3 cv with h | h
    · exact cd f g hf hg h
    · exact disj_symm _ _ (cd g f hg hf h)

/-- **Prop. U(b), development form, from the lemma-level hypotheses.** -/
theorem geomForward_of_lemmas (H : W → Nat) (extW : W → W) (x1 : W → W → Bool) (bodyW : W → W)
    (asm : W → Nat → Option Bool) (isSrc : W → Nat → Bool) (ds dr : W → Rat)
    (hE : ExtMeaning extW x1 bodyW) (hP : ParseSpec bodyW (meshCon H)) (hT : TFwdSpec (meshCon H) ds dr)
    (hK : KindsOK (meshCon H) asm isSrc) (h1 : Class1DisjSpec (meshCon H) extW asm)
    (h2 : Lemma72CertSpec (meshCon H) extW x1 asm isSrc ds dr)
    (h73 : Lemma73Spec (meshCon H) extW asm isSrc ds dr) (h74 : Lemma74Spec (meshCon H) extW isSrc ds dr)
    (hR1 : R1StarSpec (meshCon H) extW asm isSrc ds dr) (hFan : FanDisjSpec (meshCon H)) :
    GeomForwardSpec H extW := by
  intro x src hp e σ β he hσl hσT hβ
  have hd := extDecodes_of_meaning extW x1 bodyW hE x src hp e he
  obtain ⟨X, Lay, V, Hgt, Adm, C, Γ, hD, hC, hΓ⟩ := hT x src hp e σ β hd hσl hσT hβ
  exact geometric_of_unfolding _ _ X hD.1
    (pairwise_of_lemmas (meshCon H) extW x1 bodyW asm isSrc ds dr hE hP hK h1 h2 h73 h74 hR1 hFan
      x src hp e σ β he hσl hσT hβ X Lay V Hgt Adm C Γ hD hC hΓ)

/-- **Prop. U(b) on forward masks for CON's body** (every coefficient height `H`), from the
lemma-level hypotheses, Corollary T as a parameter, and VAL's Theorem V. -/
theorem ubForward_of_lemmas (H : W → Nat) (extW : W → W) (x1 : W → W → Bool) (bodyW : W → W)
    (asm : W → Nat → Option Bool) (isSrc : W → Nat → Bool) (ds dr : W → Rat)
    (hV : TheoremVSpec (Con.bodyData H)) (hE : ExtMeaning extW x1 bodyW) (hP : ParseSpec bodyW (meshCon H))
    (hT : TFwdSpec (meshCon H) ds dr) (hK : KindsOK (meshCon H) asm isSrc)
    (h1 : Class1DisjSpec (meshCon H) extW asm) (h2 : Lemma72CertSpec (meshCon H) extW x1 asm isSrc ds dr)
    (h73 : Lemma73Spec (meshCon H) extW asm isSrc ds dr) (h74 : Lemma74Spec (meshCon H) extW isSrc ds dr)
    (hR1 : R1StarSpec (meshCon H) extW asm isSrc ds dr) (hFan : FanDisjSpec (meshCon H)) :
    Fib.UbForwardSpec (meshCon H) extW :=
  ubForward_of_geometric H extW hV (extDecodes_of_meaning extW x1 bodyW hE)
    (geomForward_of_lemmas H extW x1 bodyW asm isSrc ds dr hE hP hT hK h1 h2 h73 h74 hR1 hFan)

end ConvexUnfolding.SectionI.Fib.FwdB
