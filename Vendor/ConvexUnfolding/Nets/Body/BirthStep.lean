module

public import ConvexUnfolding.Nets.Body.BirthInv
public import ConvexUnfolding.Polyhedron.Generator.CyclicHistory

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The per-birth step of the fixed-part size bound

Module `ConvexUnfolding.Nets.Body.BirthStep`, namespace
`ConvexUnfolding.SectionI.Con`.

* `coordExprs f`: the twelve coordinate circuits of a facet; `CoordUB U f`: each has an annotation
  with every majorant exponent and the domain `≤ U` (`UB`).
* `BInv U Xd f := Oriented f ∧ 1 ≤ Xd·A(f) ∧ CoordUB U f`, `A(f)` the reference area
  (`= |det f|`, `rabs_det`).
* `binv_mono`, `binv_rotate`: monotone in `U`, `Xd`; invariant under the cyclic turns.
* **`birth_step`**: if `BInv U Xd f`, the birth `b` is positive, `1 ≤ Xb·b_i`, the four birth constants
  (relief, `b0`, `b1`, `b2`) have magnitude exponent `≤ U`, and `bitLength (Xb·Xd) ≤ R`, then every
  child `g ∈ split f b` satisfies `BInv (stepU U R) (Xd·Xb) g` with
  `stepU U R = 50170·U + 3402·R + 157407`.

Uses `lin_sound`, `birth_invok`, the inherited `child_area`, `area_cycle`, `split_jets`,
`split_oriented`. Nothing about the actual 887-action history is proved here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con

open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.AnalyticCircuit
open ConvexUnfolding.SectionC.LiteralStellarBirth ConvexUnfolding.SectionC.LiteralStellarHistory
open ConvexUnfolding.SectionC.StellarOrientation ConvexUnfolding.SectionC.CyclicHistory
open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.StellarHistoryJet (Birth)
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength)

/-- The twelve coordinate circuits of a facet. -/
def coordExprs (f : EFacet) : List Expr :=
  [f.p0.x,f.p0.y,f.p0.z,f.p1.x,f.p1.y,f.p1.z,f.p2.x,f.p2.y,f.p2.z,f.normal.x,f.normal.y,f.normal.z]

/-- Every coordinate circuit has an annotation bounded by `U`. -/
def CoordUB (U : Nat) (f : EFacet) : Prop := ∀ e, e∈coordExprs f → ∃ a, annotate e=some a ∧ UB a U

/-- The invariant carried through the fixed history. -/
def BInv (U Xd : Nat) (f : EFacet) : Prop :=
  Oriented f ∧ 1≤(Xd:Rat)*(totalJet (area f)).value ∧ CoordUB U f

/-- The growth of the coordinate bound through one birth. -/
def stepU (U R : Nat) : Nat := 50170*U+3402*R+157407

theorem coordUB_mono {U U' : Nat} {f : EFacet} (h : CoordUB U f) (hU : U≤U') : CoordUB U' f := by
  intro e he
  obtain ⟨a,ha,hb⟩ := h e he
  exact ⟨a,ha,ub_mono hb hU⟩

theorem binv_mono {U U' Xd Xd' : Nat} {f : EFacet} (h : BInv U Xd f) (hU : U≤U') (hX : Xd≤Xd') :
    BInv U' Xd' f := by
  refine ⟨h.1,?_,coordUB_mono h.2.2 hU⟩
  have hA := Rat.le_of_lt h.1.2
  have hc : (Xd:Rat)≤(Xd':Rat) := by exact_mod_cast hX
  have := Rat.mul_le_mul_of_nonneg_right hc hA
  exact Rat.le_trans h.2.1 this

theorem coordExprs_rotate (t : Turn) (f : EFacet) :
    ∀ e, e∈coordExprs (rotate t f) → e∈coordExprs f := by
  intro e he
  cases t <;> simp only [coordExprs,rotate,cycle,List.mem_cons,List.not_mem_nil,or_false] at he ⊢ <;>
    grind

theorem area_rotate (t : Turn) (f : EFacet) :
    (totalJet (area (rotate t f))).value=(totalJet (area f)).value := by
  cases t with
  | stay => rfl
  | once =>
    rw [area_jet,area_jet]
    show (StellarHistoryJet.area f.jet.cycle).value=_
    rw [StellarHistoryJet.area_cycle]
  | twice =>
    rw [area_jet,area_jet]
    show (StellarHistoryJet.area f.jet.cycle.cycle).value=_
    rw [StellarHistoryJet.area_cycle,StellarHistoryJet.area_cycle]

theorem binv_rotate {U Xd : Nat} (t : Turn) {f : EFacet} (h : BInv U Xd f) : BInv U Xd (rotate t f) := by
  refine ⟨rotate_oriented t f h.1,?_,fun e he => h.2.2 e (coordExprs_rotate t f e he)⟩
  rw [area_rotate]; exact h.2.1

/-- The reference area of an oriented facet is `|det|`. -/
theorem rabs_det (f : EFacet) (hf : Oriented f) : rabs f.jet.det=(totalJet (area f)).value := by
  have hc : (totalJet f.normal.z).value*(totalJet f.normal.z).value=1 := hf.1.2.2.2.2.1.1
  have hAv : (totalJet (area f)).value=f.jet.det/(totalJet f.normal.z).value := by
    rw [area_jet,StellarHistoryJet.area_value]; rfl
  have hpos := hf.2
  rcases unit_cases _ hc with h1|h1 <;> rw [h1] at hAv
  · have e : f.jet.det/(1:Rat)=f.jet.det := by grind
    rw [e] at hAv
    rw [hAv] at hpos ⊢
    unfold rabs; simp [Rat.le_of_lt hpos]
  · have e : f.jet.det/(-1:Rat)= -f.jet.det := by grind
    rw [e] at hAv
    rw [hAv] at hpos ⊢
    have hn : ¬ 0≤f.jet.det := by grind
    unfold rabs; simp [hn]

/-- Jet-level areas of the three children. -/
theorem jet_split_area (f : StellarHistoryJet.Facet) (b : Birth) (hf : StellarHistoryJet.Good f)
    (hb : PositiveBirth b) : ∀ g, g∈StellarHistoryJet.split f b →
      (StellarHistoryJet.area g).value=b.b0*(StellarHistoryJet.area f).value ∨
      (StellarHistoryJet.area g).value=b.b1*(StellarHistoryJet.area f).value ∨
      (StellarHistoryJet.area g).value=b.b2*(StellarHistoryJet.area f).value := by
  have hvalid := positive_valid b hb
  have hv := StellarHistoryJet.birth_reference f b hf hvalid
  have hf1 := StellarHistoryJet.cycle_good f hf
  have hf2 := StellarHistoryJet.cycle_good f.cycle hf1
  have hb1 := positive_cycle b hb
  have hb2 := positive_cycle b.cycle hb1
  have hv1 := StellarHistoryJet.reference_cycle f b _ hv
  have hv2 := StellarHistoryJet.reference_cycle f.cycle b.cycle _ hv1
  intro g hg
  simp only [StellarHistoryJet.split,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact Or.inl (child_area f b _ hf hvalid hv)
  · refine Or.inr (Or.inl ?_)
    rw [child_area f.cycle b.cycle _ hf1 (positive_valid _ hb1) hv1,StellarHistoryJet.area_cycle]
    rfl
  · refine Or.inr (Or.inr ?_)
    rw [child_area f.cycle.cycle b.cycle.cycle _ hf2 (positive_valid _ hb2) hv2,
      StellarHistoryJet.area_cycle,StellarHistoryJet.area_cycle]
    rfl

theorem split_area (f : EFacet) (b : Birth) (hf : f.Good) (hb : PositiveBirth b) :
    ∀ g, g∈split f b → (totalJet (area g)).value=b.b0*(totalJet (area f)).value ∨
      (totalJet (area g)).value=b.b1*(totalJet (area f)).value ∨
      (totalJet (area g)).value=b.b2*(totalJet (area f)).value := by
  intro g hg
  have hgj : g.jet∈StellarHistoryJet.split f.jet b := by
    rw [←split_jets]; exact List.mem_map.mpr ⟨g,hg,rfl⟩
  rw [area_jet,area_jet]
  exact jet_split_area f.jet b hf.2 hb g.jet hgj

/-- The holes of a birth are bounded when the parent and the four constants are. -/
theorem holes_ub (f : EFacet) (b : Birth) (U : Nat) (hU : CoordUB U f)
    (hc : (magnitudeExponent b.relief).getD 0≤U ∧ (magnitudeExponent b.b0).getD 0≤U ∧
      (magnitudeExponent b.b1).getD 0≤U ∧ (magnitudeExponent b.b2).getD 0≤U) :
    ∀ i, ∃ a, annotate (facetHoles f b i)=some a ∧ UB a U := by
  have hk : ∀ q : Rat, (magnitudeExponent q).getD 0≤U → ∃ a, annotate (.const q)=some a ∧ UB a U :=
    fun q hq => ⟨_,rfl,ub_mono (ub_const q) hq⟩
  have h0 : (magnitudeExponent (0:Rat)).getD 0≤U := by simp [magnitudeExponent]
  intro i
  match i with
  | 0 => exact hU _ (by simp [coordExprs,facetHoles])
  | 1 => exact hU _ (by simp [coordExprs,facetHoles])
  | 2 => exact hU _ (by simp [coordExprs,facetHoles])
  | 3 => exact hU _ (by simp [coordExprs,facetHoles])
  | 4 => exact hU _ (by simp [coordExprs,facetHoles])
  | 5 => exact hU _ (by simp [coordExprs,facetHoles])
  | 6 => exact hU _ (by simp [coordExprs,facetHoles])
  | 7 => exact hU _ (by simp [coordExprs,facetHoles])
  | 8 => exact hU _ (by simp [coordExprs,facetHoles])
  | 9 => exact hU _ (by simp [coordExprs,facetHoles])
  | 10 => exact hU _ (by simp [coordExprs,facetHoles])
  | 11 => exact hU _ (by simp [coordExprs,facetHoles])
  | 12 => exact hk _ hc.1
  | 13 => exact hk _ hc.2.1
  | 14 => exact hk _ hc.2.2.1
  | 15 => exact hk _ hc.2.2.2
  | _+16 => exact hk 0 h0

/-- A template whose coefficients are dominated by the apex `z` template's. -/
theorem lin_le_step (t : Tmpl) (U R0 R : Nat)
    (ht : t.lin.1≤50170 ∧ t.lin.2.1≤3402 ∧ t.lin.2.2≤157407) (hR : R0≤R) :
    linVal t.lin U R0≤stepU U R := by
  unfold linVal stepU
  have h1 := Nat.mul_le_mul_right U ht.1
  have h2 := Nat.mul_le_mul_right R0 ht.2.1
  have h3 := Nat.mul_le_mul_left 3402 hR
  omega

theorem tmpl_ub (H : Nat → Expr) (U R0 R : Nat) (hh : ∀ i, ∃ a, annotate (H i)=some a ∧ UB a U)
    (t : Tmpl) (hi : InvOK H R0 t) (ht : t.lin.1≤50170 ∧ t.lin.2.1≤3402 ∧ t.lin.2.2≤157407)
    (hR : R0≤R) : ∃ a, annotate (t.fill H)=some a ∧ UB a (stepU U R) := by
  obtain ⟨a,ha,hb⟩ := lin_sound H U R0 hh t hi
  exact ⟨a,ha,ub_mono hb (lin_le_step t U R0 R ht hR)⟩

theorem lin_apex : tApex.x.lin=(39021,2646,122428) ∧ tApex.y.lin=(39021,2646,122428) ∧
    tApex.z.lin=(50170,3402,157407) := by decide

theorem lin_normals :
    (tSide 0).normal.x.lin=(925,63,2878) ∧ (tSide 0).normal.y.lin=(925,63,2878) ∧
    (tSide 0).normal.z.lin=(925,63,2878) ∧ (tSide 1).normal.x.lin=(925,63,2878) ∧
    (tSide 1).normal.y.lin=(925,63,2878) ∧ (tSide 1).normal.z.lin=(925,63,2878) ∧
    (tSide 2).normal.x.lin=(925,63,2878) ∧ (tSide 2).normal.y.lin=(925,63,2878) ∧
    (tSide 2).normal.z.lin=(925,63,2878) := by decide

/-- The twelve new circuits of a birth. -/
def newExprs (H : Nat → Expr) : List Expr :=
  [tApex.x.fill H,tApex.y.fill H,tApex.z.fill H,
   (tSide 0).normal.x.fill H,(tSide 0).normal.y.fill H,(tSide 0).normal.z.fill H,
   (tSide 1).normal.x.fill H,(tSide 1).normal.y.fill H,(tSide 1).normal.z.fill H,
   (tSide 2).normal.x.fill H,(tSide 2).normal.y.fill H,(tSide 2).normal.z.fill H]

theorem split_fill (f : EFacet) (b : Birth) :
    split f b=[⟨f.p1,f.p2,tApex.fill (facetHoles f b),(tSide 0).normal.fill (facetHoles f b)⟩,
      ⟨f.p2,f.p0,tApex.fill (facetHoles f b),(tSide 1).normal.fill (facetHoles f b)⟩,
      ⟨f.p0,f.p1,tApex.fill (facetHoles f b),(tSide 2).normal.fill (facetHoles f b)⟩] := by
  rw [fill_apex,(fill_side0 f b).1,(fill_side1 f b).1,(fill_side2 f b).1]
  rfl

/-- **One birth.** -/
theorem birth_step (f : EFacet) (b : Birth) (U Xd Xb R : Nat) (hf : BInv U Xd f) (hb : PositiveBirth b)
    (hXb : 1≤(Xb:Rat)*b.b0 ∧ 1≤(Xb:Rat)*b.b1 ∧ 1≤(Xb:Rat)*b.b2)
    (hc : (magnitudeExponent b.relief).getD 0≤U ∧ (magnitudeExponent b.b0).getD 0≤U ∧
      (magnitudeExponent b.b1).getD 0≤U ∧ (magnitudeExponent b.b2).getD 0≤U)
    (hR : bitLength (Xb*Xd)≤R) :
    ∀ g, g∈split f b → BInv (stepU U R) (Xd*Xb) g := by
  obtain ⟨ho,hA,hU⟩ := hf
  have hdet : 1≤(Xd:Rat)*rabs f.jet.det := by rw [rabs_det f ho]; exact hA
  obtain ⟨_,iax,iay,iaz,i0x,i0y,i0z,i1x,i1y,i1z,i2x,i2y,i2z⟩ := birth_invok f b Xb Xd ho.1 hb hXb hdet
  have hh := holes_ub f b U hU hc
  have T := tmpl_ub (facetHoles f b) U (bitLength (Xb*Xd)) R hh
  obtain ⟨lax,lay,laz⟩ := lin_apex
  obtain ⟨l0x,l0y,l0z,l1x,l1y,l1z,l2x,l2y,l2z⟩ := lin_normals
  have hnew : ∀ e, e∈newExprs (facetHoles f b) → ∃ a, annotate e=some a ∧ UB a (stepU U R) := by
    intro e he
    simp only [newExprs,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact T _ iax (by rw [lax]; decide) hR
    · exact T _ iay (by rw [lay]; decide) hR
    · exact T _ iaz (by rw [laz]; decide) hR
    · exact T _ i0x (by rw [l0x]; decide) hR
    · exact T _ i0y (by rw [l0y]; decide) hR
    · exact T _ i0z (by rw [l0z]; decide) hR
    · exact T _ i1x (by rw [l1x]; decide) hR
    · exact T _ i1y (by rw [l1y]; decide) hR
    · exact T _ i1z (by rw [l1z]; decide) hR
    · exact T _ i2x (by rw [l2x]; decide) hR
    · exact T _ i2y (by rw [l2y]; decide) hR
    · exact T _ i2z (by rw [l2z]; decide) hR
  have hold : ∀ e, e∈coordExprs f → ∃ a, annotate e=some a ∧ UB a (stepU U R) := by
    intro e he
    obtain ⟨a,ha,hb'⟩ := hU e he
    exact ⟨a,ha,ub_mono hb' (by unfold stepU; omega)⟩
  have harea : ∀ g, g∈split f b → 1≤((Xd*Xb : Nat):Rat)*(totalJet (area g)).value := by
    intro g hg
    have hAp := Rat.le_of_lt ho.2
    have key : ∀ beta : Rat, 1≤(Xb:Rat)*beta → (totalJet (area g)).value=beta*(totalJet (area f)).value →
        1≤((Xd*Xb : Nat):Rat)*(totalJet (area g)).value := by
      intro beta hbeta hg'
      rw [hg']
      have e : ((Xd*Xb : Nat):Rat)*(beta*(totalJet (area f)).value)=
          ((Xb:Rat)*beta)*((Xd:Rat)*(totalJet (area f)).value) := by push_cast; grind
      rw [e]; exact one_le_mul_rat _ _ hbeta hA
    rcases split_area f b ho.1 hb g hg with h|h|h
    · exact key _ hXb.1 h
    · exact key _ hXb.2.1 h
    · exact key _ hXb.2.2 h
  intro g hg
  refine ⟨split_oriented f b ho hb g hg,harea g hg,?_⟩
  rw [split_fill] at hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl <;> intro e he <;>
    simp only [coordExprs,T3.fill,List.mem_cons,List.not_mem_nil,or_false] at he <;>
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first
    | (apply hold; simp [coordExprs]; done)
    | (apply hnew; simp [newExprs]; done)

end ConvexUnfolding.SectionI.Con
