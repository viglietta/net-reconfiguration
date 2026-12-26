module

public import ConvexUnfolding.Nets.TheoremT.RefBox
public import ConvexUnfolding.Nets.TheoremT.Row1

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `corT_con_body6`: `corT_con_body5` with the box, the depth and `hDL` discharged

Module `ConvexUnfolding.Nets.TheoremT.Body6`, namespace `ConvexUnfolding.SectionI.TheoremT`.

**What is proved.**
* `anc_length_le`: the ancestor list with fuel `n` has length `≤ n` (so `D := F − 1` bounds every depth);
* `inj_length_le`: an injective map of `[0, F)` into a list `l` gives `F ≤ l.length`;
* `tree_count`: if the tree's faces are pairwise distinct facets of `o.facets` (`hfac`, `hinj`) then
  `F ≤ 1798 + 2N` (CON's facet count), hence `F − 1 < 2^bitLength (1799 + 2N)`;
* **`corT_con_body6`**: `corT_con_body5`'s conclusion with `D = F − 1`, **without** the hypotheses
  `hu hv ha hb` (box, from `RefBox.facet_box16`), `D`, `hD`, `hDL` (from `anc_length_le` and `tree_count`),
  and with the new elementary hypothesis `hinj` (distinct tree faces are distinct facets — true for any dual
  spanning tree of the body).

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC ConvexUnfolding.SectionI.PropW

theorem anc_length_le (parent : Nat → Nat) : ∀ n i, (anc parent n i).length ≤ n := by
  intro n
  induction n with
  | zero => intro i; simp [anc]
  | succ n ih =>
    intro i
    unfold anc
    split
    · simp
    · simp only [List.length_cons]; have := ih (parent i); omega

theorem inj_length_le {α : Type} (g : Nat → α) (l : List α) :
    ∀ F, (∀ i, i<F → g i∈l) → (∀ i j, i<F → j<F → g i=g j → i=j) → F ≤ l.length := by
  intro F
  induction F generalizing l with
  | zero => intro _ _; exact Nat.zero_le _
  | succ F ih =>
    intro hm hi
    have hmem := hm F (by omega)
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hmem
    have h := ih (l1++l2) (by
      intro i hiF
      have hgi := hm i (by omega)
      rcases List.mem_append.mp hgi with h|h
      · exact List.mem_append.mpr (Or.inl h)
      · rcases List.mem_cons.mp h with h|h
        · exact absurd (hi i F (by omega) (by omega) h) (by omega)
        · exact List.mem_append.mpr (Or.inr h))
      (fun i j hi' hj' e => hi i j (by omega) (by omega) e)
    simp only [List.length_append, List.length_cons] at h ⊢
    omega

/-- **The tree has at most CON's facet count of faces.** -/
theorem tree_count (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o)
    (F : Nat) (fac : Nat → LiteralStellarBirth.EFacet) (hfac : ∀ i, i<F → fac i∈o.facets)
    (hinj : ∀ i j, i<F → j<F → fac i=fac j → i=j) :
    F ≤ 1798+2*Interface.srcN x ∧ F-1<2^bitLength (1799+2*(schedP H x o).N) := by
  obtain ⟨p, hp, _, _, _, _, _, _, hlen, _⟩ := Con.construct_spec x src hx (compressionBits (H x))
    (1/power (reliefExponent (H x)))
  have e := Con.output_unique _ _ _ o p hr hp
  subst e
  have h1 := inj_length_le fac o.facets F hfac hinj
  rw [hlen] at h1
  refine ⟨h1, ?_⟩
  have h2 := Fib.HSchedule.lt_two_pow_bitLength (1799+2*(schedP H x o).N)
  have hN : (schedP H x o).N=Interface.srcN x := rfl
  rw [hN] at h2 ⊢
  omega

/-- **Corollary T for CON's body, sixth form.** `corT_con_body5` with `D = F − 1` and without
`hu hv ha hb D hD hDL`; new hypothesis `hinj`. -/
theorem corT_con_body6 (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o)
    (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3) (Lay Bod : Nat → Triangle Rat) (c0 : Point Rat)
    (Hgt : Nat → Fin 3 → Rat) (U : Nat → Fin 3 → Point Rat) (fac : Nat → LiteralStellarBirth.EFacet)
    (hF : 0<F) (hp : ∀ i, 0<i → parent i<i)
    (htL : TreeGlued F parent left right Lay) (htB : TreeGlued F parent left right Bod)
    (hnd : ∀ i, i<F → Nondegenerate (Lay i))
    (hc0 : cmul c0 (hingeVec Bod 0)=hingeVec Lay 0) (hc0pos : 0<sq c0) (hh0 : 0<n1 (hingeVec Lay 0))
    (hHg : ∀ i, 0<i → i<F → Hgt i 0=Hgt (parent i) (left i) ∧ Hgt i 1=Hgt (parent i) (right i))
    (hU : FirstOrderField F parent left right Lay Hgt U)
    (hfac : ∀ i, i<F → fac i ∈ o.facets)
    (hinj : ∀ i j, i<F → j<F → fac i=fac j → i=j)
    (hzL : ∀ i, i<F → HasRatio (Lay i) (refZ fac i))
    (hzB : ∀ i, i<F → HasRatio (Bod i) (bodZ (tSched H x) fac i))
    (hhv : ∀ i, i<F → hingeVec Lay i=PropW.faceU ((fac i).value 0))
    (hHa : ∀ i, i<F → PropW.faceA ((fac i).value 0)=Hgt i 1-Hgt i 0 ∧ PropW.faceB ((fac i).value 0)=Hgt i 2-Hgt i 0)
    (hpos : ∀ i, i<F → 0<det (PropW.faceU ((fac i).value 0)) (PropW.faceV ((fac i).value 0)))
    (Rr Bw : Rat) (hBw : 0 ≤ Bw) (hBw4 : Bw ≤ 4) (hRr16 : Rr ≤ 16)
    (hRad : ∀ i, i<F → n1 (Lay i).a ≤ Rr ∧ n1 (Lay i).b ≤ Rr ∧ n1 (Lay i).c ≤ Rr) :
    CorTF F Bod Lay U (AdmW Bw)
      (tSched H x*(XCO4 16 Bw Rr (F-1) o+GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T))
      (GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T) := by
  have hbox := fun i (hi : i<F) => facet_box16 H x src hx o hr (fac i) (hfac i hi)
  have hD : ∀ i, i<F → (anc parent i i).length ≤ F-1 := fun i hi =>
    Nat.le_trans (anc_length_le parent i i) (by omega)
  exact corT_con_body5 H x src hx o hr F parent left right Lay Bod c0 Hgt U fac hF hp htL htB hnd hc0 hc0pos hh0
    hHg hU hfac hzL hzB hhv hHa hpos (fun i hi => (hbox i hi).1) (fun i hi => (hbox i hi).2.1)
    (fun i hi => (hbox i hi).2.2.1) (fun i hi => (hbox i hi).2.2.2) Rr Bw (F-1) hBw hBw4 hRr16 hD
    (tree_count H x src hx o hr F fac hfac hinj).2 hRad

end ConvexUnfolding.SectionI.TheoremT
