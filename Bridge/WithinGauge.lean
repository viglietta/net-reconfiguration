import Bridge.WithinPlacement
import ConvexUnfolding.Nets.Canonical.WContactGauge

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Forward.Within
open ConvexUnfolding TriangleSemantics PlaneRigidity MaskAdapter MaskPermutation
open SectionI SectionI.PropW SectionI.PropW.Rows SectionI.PropW.FlatBind
open SectionI.PropW.FlatSep SectionJ.Canonical
open SectionH.CountingExterior.ExteriorMesh

open SectionI.PropW.IdentCore SectionI.Interface
open SingleCut SectionJ.TheoremT.SourcePhase
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

open Chain
open Chain.Cuts hiding Table
open RationalTreeDevelopment SectionI.Fib
variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    {p q H C A k f : Nat} {mask : List Bool}

open ConnectedDevelopment CanonicalTreeUnfolding
open SectionH.CountingExterior.ExteriorDecode

open SectionJ.Development
variable {reg} (w : Table) (z : Scene I reg p q H C A k f mask)
    {L : Nat} (fine : Precision I.problem p q L) (l : Live reg mask)

open SectionI.TheoremT SectionI.PropW.BindData

def heights (I : Instance n) (p q H i : Nat) := altitude I p q H (labOf i)

def raw (U : Nat → Fin 3 → Point Rat) (g i : Nat) :=
  smul (1 / (denB:Rat)) (U g (wFiniteCorner i))

abbrev field := raw (velocity reg w z.speed)
abbrev computed (I : Instance n) (p q H : Nat) := fieldAt w.fc w.steps (heights I p q H)

include l fine in
theorem strain (g : Nat) (hg : g < w.n) (a b : Nat) (ha : a < 3) (hb : b < 3) :
    2*dot (sub (cpt w.fc g b) (cpt w.fc g a))
      (sub (field w z g b) (field w z g a)) =
      (heights I p q H (cid w.fc g b)-heights I p q H (cid w.fc g a))*
      (heights I p q H (cid w.fc g b)-heights I p q H (cid w.fc g a)) := by
  let u : Fin 3 := ⟨a,ha⟩
  let v : Fin 3 := ⟨b,hb⟩
  have hgt (r : Fin 3) : heights I p q H (cid w.fc g r.val) =
      (GuardReady.chart I p q H (GuardOrder.label D (face reg (w.loc g))
        ((rot reg w g).index r))).z := by
    rw [read reg w hg,high _ _ _ _ _ ((w.record g hg).2.2.1 r)]
    rfl
  have m := limit reg w hg
  have sig := z.frame.field.2 _ (GuardTree.limit z.route _ m)
  simp only [Rat.zero_mul,Rat.add_zero] at sig
  rw [w_raw_corner w.fc g v,w_raw_corner w.fc g u,field,raw,raw,
    w_finite_corner v,w_finite_corner u,w_scale_strain _ (by decide +kernel),
    ← placement w z fine l g hg,hgt v,hgt u,← GuardTree.name reg.mesh z.route _ m,
    ← GuardTree.name reg.mesh z.route _ m]
  simp only [pull,Scene.reference,originalLayout,velocity,Scene.speed,GuardTree.restore,corner_permute]
  exact sig _ _

include l fine in
theorem gauge :
    ∃ α β : Point Rat, ∀ g, g < w.n → ∀ i, i < 3 → field w z g i =
      add (computed w I p q H g i) (caff α β (cpt w.fc g i)) := by
  suffices run : ∃ α β : Point Rat, ∀ g, g ∈ w.steps.map sG → ∀ i, i < 3 →
      field w z g i = add (computed w I p q H g i) (caff α β (cpt w.fc g i)) by
    obtain ⟨a,b,h⟩ := run
    exact ⟨a,b,fun g hg => h g (w.covered g hg)⟩
  apply w_gauge_run w.fc (zOf w.fc (heights I p q H)) w.steps w.root
    (field w z) w.ready w.rootEdge
  intro s hs
  have hz := w_step_nondegenerate w.fc w.depth s (w.control s hs)
  have hh := w.hinges s hs
  have hind : sKa s < 3 ∧ sKb s < 3 ∧ sKa s ≠ sKb s := by
    by_cases e : sG s = sF s
    · obtain ⟨_,h0,h1⟩ := at_root w hs e
      rw [h0,h1]
      decide
    · simp only [wListedHinge,e,ite_false,decide_eq_true_eq] at hh
      exact ⟨hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1⟩
  obtain ⟨ha,hb,hne⟩ := hind
  refine ⟨ha,hb,hne,hz.1,at_root w hs,?_,w_step_from_strain w.fc (heights I p q H) s
    (field w z (sG s)) ha hb hne hz.2 (strain w z fine l _ (w.bounded s hs).1)⟩
  intro e
  simp only [wListedHinge,e,ite_false,decide_eq_true_eq] at hh
  obtain ⟨_,_,_,_,_,hc,hd,_,h0,h1,_⟩ := hh
  let a : Fin 3 := ⟨sKa s,ha⟩
  let b : Fin 3 := ⟨sKb s,hb⟩
  let c : Fin 3 := ⟨sFa s,hc⟩
  let d : Fin 3 := ⟨sFb s,hd⟩
  refine ⟨h0,h1,?_,?_⟩
  · have eq := (agree w z l hs e (a:=a) (b:=c) (.inl ⟨rfl,rfl⟩)).2
    change field w z (sG s) a.val = field w z (sF s) c.val
    rw [field,raw,raw,w_finite_corner,w_finite_corner,eq]
  · have eq := (agree w z l hs e (a:=b) (b:=d) (.inr ⟨rfl,rfl⟩)).2
    change field w z (sG s) b.val = field w z (sF s) d.val
    rw [field,raw,raw,w_finite_corner,w_finite_corner,eq]

end
end Bridge.Forward.Within
