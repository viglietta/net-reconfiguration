module

public import ConvexUnfolding.Nets.Body.BirthStep
public import ConvexUnfolding.Nets.Body.SizeSplit

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The fixed-part size bound from initial data: induction over the fixed actions

Module `ConvexUnfolding.Nets.Body.FixedInduction`, namespace
`ConvexUnfolding.SectionI.Con`.

* `ActOK U0 Xb a`: the birth of action `a` is positive, `1 ≤ Xb·b_i`, and its four constants have
  magnitude exponent `≤ U0`.
* `Useq U0 R k`: `U0`, then `k` times `stepU · R`. Never evaluated; it only names the constant.
* `step_binv`, **`history_binv`**: along any cyclic history whose actions are `ActOK`, the invariant
  `BInv (Useq U0 R k) (Xd0·Xb^k)` passes from the `k`-th facet list to the next (`R` bounds
  `bitLength (Xb·Xd0·Xb^j)` along the way).
* `Dof U X`, **`facetBound_of_binv`**: `BInv U X g → FacetBound (Dof U X) U g` (coordinate, normal and
  sign checks; the physical-area sign condition through the template `tPhys`).
* **`fixedPartBound_of_data`**: from initial bounds for the 24 macro facets and `ActOK` for every fixed
  action of every valid word and every `0 ≤ xi ≤ 1`, `FixedPartBound D E` with explicit closed
  `D`, `E` (in terms of `Useq`, never evaluated).

The two data hypotheses are discharged in `ConvexUnfolding.Nets.Body.FixedInitial`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con

open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.AnalyticCircuit ConvexUnfolding.SectionC.AnnotatedFiniteFamily
open ConvexUnfolding.SectionC.LiteralStellarBirth ConvexUnfolding.SectionC.LiteralStellarHistory
open ConvexUnfolding.SectionC.LiteralBodyCertificate
open ConvexUnfolding.SectionC.StellarOrientation ConvexUnfolding.SectionC.CyclicHistory
open ConvexUnfolding.SectionC.FixedGuardData ConvexUnfolding.SectionC.ReferenceEmission
open ConvexUnfolding.SectionC.PairedHistory (Cell)
open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.StellarHistoryJet (Birth)
open ConvexUnfolding.SectionB.RationalCircuitIdentities (Jet)
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength)
open ConvexUnfolding.SectionI.Interface (W srcN srcT)

/-! ## The induction -/

/-- Conditions on one fixed action. -/
def ActOK (U0 Xb : Nat) (a : Action) : Prop :=
  PositiveBirth a.birth ∧ (1≤(Xb:Rat)*a.birth.b0 ∧ 1≤(Xb:Rat)*a.birth.b1 ∧ 1≤(Xb:Rat)*a.birth.b2) ∧
    ((magnitudeExponent a.birth.relief).getD 0≤U0 ∧ (magnitudeExponent a.birth.b0).getD 0≤U0 ∧
      (magnitudeExponent a.birth.b1).getD 0≤U0 ∧ (magnitudeExponent a.birth.b2).getD 0≤U0)

/-- The coordinate bound after `k` births. -/
def Useq (U0 R : Nat) : Nat → Nat
  | 0 => U0
  | k+1 => stepU (Useq U0 R k) R

theorem useq_ge (U0 R : Nat) : ∀ k, U0≤Useq U0 R k
  | 0 => Nat.le_refl _
  | k+1 => by have := useq_ge U0 R k; show U0≤stepU (Useq U0 R k) R; unfold stepU; omega

theorem step_binv (fs : List EFacet) (s : Action) (out : List EFacet) (U U0 Xd Xb R : Nat) (hXb : 1≤Xb)
    (hU0 : U0≤U) (hf : ∀ f, f∈fs → BInv U Xd f) (ha : ActOK U0 Xb s) (hR : bitLength (Xb*Xd)≤R)
    (ho : CyclicHistory.step fs s=some out) : ∀ f, f∈out → BInv (stepU U R) (Xd*Xb) f := by
  unfold CyclicHistory.step at ho
  obtain ⟨f,hget,he⟩ := Option.bind_eq_some_iff.mp ho
  cases Option.some.inj he
  have hUle : U≤stepU U R := by unfold stepU; omega
  have hXle : Xd≤Xd*Xb := Nat.le_mul_of_pos_right Xd hXb
  obtain ⟨hb,hX,hc⟩ := ha
  have hc' : (magnitudeExponent s.birth.relief).getD 0≤U ∧ (magnitudeExponent s.birth.b0).getD 0≤U ∧
      (magnitudeExponent s.birth.b1).getD 0≤U ∧ (magnitudeExponent s.birth.b2).getD 0≤U :=
    ⟨by omega,by omega,by omega,by omega⟩
  intro g hg
  simp only [List.mem_append] at hg
  rcases hg with (hleft|hmid)|hright
  · exact binv_mono (hf g (List.mem_of_mem_take hleft)) hUle hXle
  · exact birth_step _ s.birth U Xd Xb R (binv_rotate s.turn (hf f (List.mem_of_getElem? hget))) hb hX hc' hR
      g hmid
  · exact binv_mono (hf g (List.mem_of_mem_drop hright)) hUle hXle

/-- **The invariant along a cyclic history.** -/
theorem history_binv (U0 Xd0 Xb R : Nat) (hXb : 1≤Xb) :
    ∀ (ss : List Action) (fs out : List EFacet) (k : Nat), CyclicHistory.history fs ss=some out →
      (∀ a, a∈ss → ActOK U0 Xb a) → (∀ j, j<k+ss.length → bitLength (Xb*(Xd0*Xb^j))≤R) →
      (∀ f, f∈fs → BInv (Useq U0 R k) (Xd0*Xb^k) f) →
      ∀ f, f∈out → BInv (Useq U0 R (k+ss.length)) (Xd0*Xb^(k+ss.length)) f
  | [], fs, out, k, ho, _, _, hf => by
    cases Option.some.inj ho; simpa using hf
  | s::ss, fs, out, k, ho, ha, hR, hf => by
    unfold CyclicHistory.history at ho
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp ho
    have hmid := step_binv fs s mid (Useq U0 R k) U0 (Xd0*Xb^k) Xb R hXb (useq_ge U0 R k) hf
      (ha s (by simp)) (hR k (by simp)) hm
    have e : Xd0*Xb^k*Xb=Xd0*Xb^(k+1) := by rw [Nat.pow_succ,Nat.mul_assoc]
    rw [e] at hmid
    have h := history_binv U0 Xd0 Xb R hXb ss mid out (k+1) ho (fun a h => ha a (by simp [h]))
      (fun j hj => hR j (by simp only [List.length_cons]; omega)) hmid
    have e2 : k+1+ss.length=k+(s::ss).length := by simp only [List.length_cons]; omega
    rw [e2] at h
    exact h

/-! ## From the invariant to `FacetBound` -/

/-- The physical-area circuit as a template (one inversion: `2·normal.z = ±2`). -/
def tPhys : Tmpl :=
  let e := tP1.sub tP0
  let g := tP2.sub tP0
  Tmpl.dv (e.x*g.y-e.y*g.x) (2*tN.z) 0 3

/-- Holes of a facet alone (the birth constants are zero and unused). -/
def zeroBirth : Birth := ⟨0,0,0,0⟩

theorem fill_phys (f : EFacet) : tPhys.fill (facetHoles f zeroBirth)=physicalArea f := rfl

/-- The domain bound of a facet with invariant `BInv U X`. -/
def Dof (U X : Nat) : Nat := linVal tPhys.lin U 0+bitLength (2*X)+U+9

theorem signDomain_le (a : Annotation) (B rho : Nat) (hub : UB a B)
    (hr : reciprocalExponent a.jet.value≤rho) : signDomain a≤B+rho+2 := by
  unfold signDomain
  have hd := hub.2.2.2
  have hf := hub.2.1
  revert hf
  cases a.bounds.first <;> simp [MLe] <;> omega

theorem secondExponent_le (a : Annotation) (B : Nat) (hub : UB a B) : secondExponent a≤B := by
  unfold secondExponent
  have h := hub.2.2.1
  revert h
  cases a.bounds.second <;> simp [MLe]

theorem coordinates_single (g : EFacet) : ∀ c, c∈coordinates [g] → c.circuit∈coordExprs g := by
  intro c hc
  simp only [coordinates,List.flatMap_cons,List.flatMap_nil,List.append_nil,pointCoordinates,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with ((rfl|rfl|rfl)|(rfl|rfl|rfl))|(rfl|rfl|rfl) <;> simp [coordinateRecord,coordExprs]

theorem checkSign_of (s : SignCondition) (a : Annotation) (ha : annotate s.circuit=some a)
    (hs : CorrectSign s) : checkSign s=some a := by
  have hcond : (if s.positive then 0<a.jet.value else a.jet.value≠0) := by
    rw [annotate_jet_eq _ _ ha]; exact hs.2
  simp [checkSign,ha,hcond]

/-- **Facet bound from the invariant.** -/
theorem facetBound_of_binv (U X : Nat) (g : EFacet) (h : BInv U X g) : FacetBound (Dof U X) U g := by
  obtain ⟨ho,hA,hU⟩ := h
  have hD : U+5≤Dof U X := by unfold Dof; omega
  refine ⟨fun c hc => ?_,fun e he => ?_,fun s hs => ?_⟩
  · obtain ⟨a,ha,hub⟩ := hU _ (coordinates_single g c hc)
    have hcorr := coordinates_correct [g] (by simp; exact ho.1) c hc
    have hj := annotate_jet_eq _ _ ha
    have hchk : checkCoordinate c=some a := by
      have hcond : a.jet.value=c.reference ∧ a.jet.slope=0 := by rw [hj]; exact hcorr.2
      simp [checkCoordinate,ha,hcond]
    exact ⟨a,hchk,by have := hub.2.2.2; omega,secondExponent_le a U hub⟩
  · have hm : e∈coordExprs g := by
      simp only [normals,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_cons,
        List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl <;> simp [coordExprs]
    obtain ⟨a,ha,hub⟩ := hU e hm
    exact ⟨a,ha,by have := hub.2.2.2; omega⟩
  · have hcs := signs_correct [g] (by simp; exact ho) s hs
    have hc : (totalJet g.normal.z).value*(totalJet g.normal.z).value=1 := ho.1.2.2.2.2.1.1
    simp only [signs,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_cons,
      List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl
    · -- physical area
      have hh := holes_ub g zeroBirth U hU (by simp [zeroBirth,magnitudeExponent])
      have hinv : InvOK (facetHoles g zeroBirth) 0 tPhys := by
        refine ⟨invok_of_noInv _ _ _ (by decide),⟨trivial,trivial⟩,?_,?_⟩
        · show (Jet.mul (Jet.constant 2) (totalJet g.normal.z)).value≠0
          rcases unit_cases _ hc with h1|h1 <;> simp [Jet.mul,Jet.constant,h1] <;> decide +kernel
        · show reciprocalExponent (Jet.mul (Jet.constant 2) (totalJet g.normal.z)).value≤0*0+3
          apply recip_unit
          rcases unit_cases _ hc with h1|h1 <;> simp [Jet.mul,Jet.constant,h1] <;> unfold rabs <;> decide +kernel
      obtain ⟨a,ha,hub⟩ := lin_sound _ U 0 hh tPhys hinv
      rw [fill_phys] at ha
      refine ⟨a,checkSign_of _ a ha hcs,?_⟩
      have hj := annotate_jet_eq _ _ ha
      have hv : a.jet.value=(totalJet (area g)).value/2 := by rw [hj]; exact physicalArea_value g
      have hpos := ho.2
      have hr : reciprocalExponent a.jet.value≤bitLength (2*X)+2 := by
        apply recip_le
        · rw [hv]; intro h0; grind
        · rw [hv]
          have hn : 0≤(totalJet (area g)).value/2 := by grind
          have e1 : rabs ((totalJet (area g)).value/2)=(totalJet (area g)).value/2 := by
            unfold rabs; simp [hn]
          rw [e1]
          have e2 : ((2*X : Nat):Rat)*((totalJet (area g)).value/2)=(X:Rat)*(totalJet (area g)).value := by
            push_cast; grind
          rw [e2]; exact hA
      have := signDomain_le a _ _ hub hr
      unfold Dof; omega
    · -- vertical normal component
      obtain ⟨a,ha,hub⟩ := hU g.normal.z (by simp [coordExprs])
      refine ⟨a,checkSign_of _ a ha hcs,?_⟩
      have hj := annotate_jet_eq _ _ ha
      have hr : reciprocalExponent a.jet.value≤0*0+3 := by
        apply recip_unit
        rw [hj, rabs_unit _ hc]; exact Rat.le_refl
      have := signDomain_le a _ _ hub hr
      omega

/-! ## Assembly from initial data -/

/-- The input-independent bound on the number of bits of the area reciprocals along the history. -/
def fixedR (Xd0 Xb : Nat) : Nat := bitLength (Xd0*Xb^887)

/-- **`FixedPartBound` from the initial data.** -/
theorem fixedPartBound_of_data (U0 Xd0 Xb : Nat) (hXb : 1≤Xb)
    (hinit : ∀ env, CircuitProgram.run [] MacroCircuitData.program=some env →
      ∀ f, f∈MacroCircuitLift.facets env → BInv U0 Xd0 f)
    (hact : ∀ x src, BinarySource.parse x=some src → ∀ xi : Rat, 0≤xi → xi≤1 →
      ∀ a, a∈fixedActions (relief (srcN x) (srcT x) xi) → ActOK U0 Xb a) :
    FixedPartBound (Dof (Useq U0 (fixedR Xd0 Xb) 887) (Xd0*Xb^887)) (Useq U0 (fixedR Xd0 Xb) 887) := by
  intro x src hx xi h0 h1 env cs hlen hrun hcyc g hg
  obtain ⟨t,f,hf,rfl⟩ := mem_referenceCells_facet cs hlen g hg
  have hR : ∀ j, j<0+(fixedActions (relief (srcN x) (srcT x) xi)).length →
      bitLength (Xb*(Xd0*Xb^j))≤fixedR Xd0 Xb := by
    intro j hj
    rw [fixed_actions_count] at hj
    apply bitLength_mono
    have e : Xb*(Xd0*Xb^j)=Xd0*Xb^(j+1) := by rw [Nat.pow_succ]; grind
    rw [e]
    have key : ∀ n, j+1≤n → Xd0*Xb^(j+1)≤Xd0*Xb^n :=
      fun n hn => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hXb hn)
    exact key 887 (by omega)
  have hinit' : ∀ f, f∈MacroCircuitLift.facets env → BInv (Useq U0 (fixedR Xd0 Xb) 0) (Xd0*Xb^0) f := by
    intro f hf; simpa [Useq] using hinit env hrun f hf
  have hb := history_binv U0 Xd0 Xb (fixedR Xd0 Xb) hXb _ _ _ 0 hcyc (hact x src hx xi h0 h1) hR hinit' f hf
  rw [fixed_actions_count,Nat.zero_add] at hb
  exact facetBound_of_binv _ _ _ (binv_rotate t hb)

end ConvexUnfolding.SectionI.Con
