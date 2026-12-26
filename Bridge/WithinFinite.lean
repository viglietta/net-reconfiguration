import Bridge.WithinMoving
import ConvexUnfolding.Nets.Canonical.WExplicitPairs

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

open SectionI.TheoremT SectionI.PropW.BindData SectionC.DyadicBounds

open SectionI.PropW.IdentCheck SectionI.Strong

structure Certificate (d : Table) (I : Instance n) (p q H : Nat) where
  reps : Nat → Nat → Nat
  core : Nat → CoreE
  code : Nat → Nat
  rows : Nat → Nat
  pairs : Nat
  count : Nat
  virtuals : Nat
  size : d.n≤2048
  classes : d.steps.all (wClassStep reps)=true
  coords : ∀ g, g<d.n → wCoordinateCheck d.fc g=true
  sweep : ∀ a b, a<d.n → b<d.n → a≠b → WExplicitPair d.fc core pairs a b ∨ WExplicitPair d.fc core pairs b a
  profile : ∀ i, i<pairs → wCoreProfile d.fc reps rows count virtuals vRec (core i) (code i)=true
  row : ∀ r, r<count → rowMargin (Padded.T I.problem)/2<rowC d.fc (computed d I p q H) (rows r)
  virtual : ∀ r, r<virtuals → d.fc=fcA ∧ vRec r∈vrListA ∧
    rowMargin (Padded.T I.problem)/2<vrC (computed d I p q H) (vRec r)

variable (space : 2*Padded.count I.problem+3500 ≤ f)
    (t : Certificate w I p q H)
include fine l space t

private theorem core_case (a b r : Nat) (ha : a < w.n) (hb : b < w.n)
    (sep : Separate t.reps a b) (hr : r < t.pairs)
    (e0 : min (t.core r).1 (t.core r).2.1 = a) (e1 : max (t.core r).1 (t.core r).2.1 = b) :
    Drawing.Apart (drawing w z a) (drawing w z b) := by
  have size := t.size
  have cert := t.profile r hr
  unfold wCoreProfile at cert
  rw [e0,e1] at cert
  by_cases tag : t.code r % 16 < 12
  · simp only [tag,ite_true] at cert
    exact profile w z fine l space t.reps t.rows t.count t.row a b (t.code r)
      ha hb (by omega) (by omega) sep tag cert
  simp only [tag,ite_false,Bool.and_eq_true,decide_eq_true_eq] at cert
  let v := vRec (t.code r % 16 - 12)
  obtain ⟨hfc,hv,margin⟩ := t.virtual _ cert.1
  have hp : wVirtualProfile w.fc v a b = true := cert.2
  have hid : v.1 = a ∧ v.2.1 = b ∧ v.2.2.1 < 3 ∧ v.2.2.2.1 < 3 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1
  obtain ⟨ag,bg,hi,hj⟩ := hid
  clear e0 e1
  subst a
  subst b
  have common := w_virtual_common_point w.fc v v.1 v.2.1 hp hi hj
  have same : cpt w.fc v.1 v.2.2.1 = cpt w.fc v.2.1 v.2.2.2.1 := congrArg toQ common
  obtain ⟨α,β,eq⟩ := gauge w z fine l
  have val : rowMargin (Padded.T I.problem)/2 < vrC (field w z) v := by
    rw [w_matched_virtual w.fc _ (computed w I p q H) α β w.n v ha hb hi hj
      (fun g i hg h => eq g hg i h) same]
    exact margin
  obtain ⟨hc,hΓ⟩ := accuracy z fine space
  have pol := Rat.mul_lt_mul_of_pos_left val (by decide +kernel : 0 < wVScale)
  have gap : loss z < wVScale*vrC (field w z) v := by grind only
  exact virtual w.n (drawing w z) (vectors w z) (field w z) _ _
    (by rw [← hfc]; exact control w z fine l) hc
    (fun g i => by rw [field,raw,w_finite_corner]) v hv ha hb
    (by rw [← hfc]; exact hp) gap

private theorem explicit (a b : Nat) (ha : a < w.n) (hb : b < w.n)
    (sep : Separate t.reps a b) (hit : WExplicitPair w.fc t.core t.pairs a b) :
    Drawing.Apart (drawing w z a) (drawing w z b) := by
  have hT := control w z fine l
  have hc := (accuracy z fine space).1
  have size := t.size
  rcases hit with h|h|h|⟨tag,ht,h⟩|⟨r,hr,⟨h0,h1⟩|⟨h0,h1⟩⟩
  · exact coordinate w.fc w.n _ _ _ _ hT hc a b ha hb (t.coords a ha) (0,-1) true true rfl h
  · exact coordinate w.fc w.n _ _ _ _ hT hc a b ha hb (t.coords a ha) (1,0) false false rfl h
  · exact coordinate w.fc w.n _ _ _ _ hT hc a b ha hb (t.coords a ha) (-1,0) false true rfl h
  · apply nine (wEdgeVector (wNatPosition (drawing w z)) a b tag)
    intro i j
    rw [w_axis_side]
    exact moving w z fine l space a b i.val j.val tag ha hb (by omega) (by omega)
      i.isLt j.isLt ht (.inl (h i.val i.isLt j.val j.isLt))
  · by_cases le : a ≤ b
    · exact core_case w z fine l space t a b r ha hb sep hr (by rw [h0,h1,Nat.min_eq_left le])
        (by rw [h0,h1,Nat.max_eq_right le])
    · have ge : b ≤ a := by omega
      exact (core_case w z fine l space t b a r hb ha sep.flip hr
        (by rw [h0,h1,Nat.min_eq_right ge]) (by rw [h0,h1,Nat.max_eq_left ge])).symm
  · by_cases le : b ≤ a
    · exact (core_case w z fine l space t b a r hb ha sep.flip hr
        (by rw [h0,h1,Nat.min_eq_left le]) (by rw [h0,h1,Nat.max_eq_right le])).symm
    · have ge : a ≤ b := by omega
      exact core_case w z fine l space t a b r ha hb sep hr
        (by rw [h0,h1,Nat.min_eq_right ge]) (by rw [h0,h1,Nat.max_eq_left ge])

theorem finite (a b : Nat) (ha : a < w.n) (hb : b < w.n) (ne : a ≠ b)
    (u : PairClasses.Unglued M mask (face reg (w.loc a)) (face reg (w.loc b))) :
    Drawing.Apart (z.actual (face reg (w.loc a))) (z.actual (face reg (w.loc b))) := by
  have sep := separate w l t.classes ha hb u
  apply recover w z
  rcases t.sweep a b ha hb ne with x|x
  · exact explicit w z fine l space t a b ha hb sep x
  · exact (explicit w z fine l space t b a hb ha sep.flip x).symm

end
end Bridge.Forward.Within
