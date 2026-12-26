module

public import ConvexUnfolding.Nets.Body.BirthTemplates
public import ConvexUnfolding.Polyhedron.StellarOrientation

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Inversion budgets of one stellar birth

Module `ConvexUnfolding.Nets.Body.BirthInv`, namespace `ConvexUnfolding.SectionI.Con`.

For a parent facet `f` with `f.Good`, a positive birth `b`, naturals `Xb`, `Xd` with
`1 ≤ Xb·b_i` (`i = 0,1,2`) and `1 ≤ Xd·|det f|`, and `R = bitLength (Xb·Xd)`:
`birth_invok` proves `InvOK (facetHoles f b) R t` for the twelve child-coordinate templates
(apex `x, y, z`, the three side normals) and for `tArea`. The reference values used are the inherited
jet identities: `|normal.z| = 1`, area `= det/normal.z`, `D = β·A` (`scalar_jets`), `z = 0`, `Z = normal.z`,
slope `= 1/b_i` (`slope_references`), `Σ 1/s_i = 1` (`weight_references`).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con

open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.LiteralStellarBirth ConvexUnfolding.SectionC.LiteralStellarScalar
open ConvexUnfolding.SectionC.StellarOrientation
open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.StellarHistoryJet (Birth)
open ConvexUnfolding.SectionB.RationalCircuitIdentities (Jet)
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength)

/-! ## Arithmetic -/

theorem rabs_mul_nonneg (k x : Rat) (hk : 0≤k) : rabs (k*x)=k*rabs x := by
  unfold rabs
  by_cases hx : 0≤x
  · have : 0≤k*x := Rat.mul_nonneg hk hx
    simp only [hx,this,ite_true]
  · have hle : k*x≤k*0 := Rat.mul_le_mul_of_nonneg_left (by grind) hk
    by_cases h : 0≤k*x
    · simp only [hx,h,ite_true,ite_false]; grind
    · simp only [hx,h,ite_false]; grind

theorem rabs_neg (x : Rat) : rabs (-x)=rabs x := by
  unfold rabs; by_cases h : 0≤x <;> by_cases h' : 0≤ -x <;> simp only [h,h',ite_true,ite_false] <;> grind

theorem rabs_sq (x : Rat) : rabs (x*x)=rabs x*rabs x := by
  by_cases hx : 0≤x
  · have := rabs_mul_nonneg x x hx
    have hr : rabs x=x := by unfold rabs; simp [hx]
    rw [this,hr]
  · have h2 : x*x=(-x)*(-x) := by grind
    have hn : 0≤ -x := by grind
    rw [h2,rabs_mul_nonneg (-x) (-x) hn,rabs_neg]
    have hr : rabs x= -x := by unfold rabs; simp [hx]
    rw [hr]

theorem unit_cases (c : Rat) (h : c*c=1) : c=1 ∨ c= -1 := by
  have h0 : (c-1)*(c+1)=0 := by grind
  rcases Rat.mul_eq_zero.mp h0 with h1|h1
  · left; grind
  · right; grind

theorem rabs_unit (c : Rat) (h : c*c=1) : rabs c=1 := by
  rcases unit_cases c h with rfl|rfl <;> unfold rabs <;> decide

theorem recip_unit (v : Rat) (R : Nat) (h : 1≤rabs v) : reciprocalExponent v≤0*R+3 := by
  have hv : v≠0 := by
    intro hz; rw [hz] at h; unfold rabs at h; exact absurd h (by decide)
  have := recip_le v 1 hv (by simpa using h)
  simpa [bitLength] using this

theorem bitLength_mono {m n : Nat} (h : m≤n) : bitLength m≤bitLength n := by
  unfold bitLength
  by_cases hm : m=0
  · simp [hm]
  · have hn : n≠0 := by omega
    simp only [hm,hn,ite_false]
    have hs := Nat.log2_self_le hm
    have : ¬ n.log2<m.log2 := by
      intro hlt
      have := (Nat.log2_lt hn).mp hlt
      omega
    omega

theorem bitLength_sq (n : Nat) : bitLength (n*n)≤2*bitLength n := by
  by_cases hn : n=0
  · simp [hn,bitLength]
  · have hnn : n*n≠0 := Nat.mul_ne_zero hn hn
    have h1 : n<2^(bitLength n) := by
      rw [bitLength_positive n hn]; exact Nat.lt_log2_self
    have h2 : n*n<2^(2*bitLength n) := by
      rw [Nat.two_mul,Nat.pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt h1 h1
    rw [bitLength_positive _ hnn]
    have := (Nat.log2_lt hnn).mpr h2
    omega

theorem one_le_mul_rat (a b : Rat) (ha : 1≤a) (hb : 1≤b) : 1≤a*b := by
  have h := Rat.mul_le_mul_of_nonneg_left hb (show (0:Rat)≤a by grind)
  grind

/-! ## Generic composition of `InvOK` -/

theorem invok_dv (h : Nat → Expr) (R : Nat) (a b : Tmpl) (k c : Nat) (ha : InvOK h R a)
    (hb : InvOK h R b) (hv : (totalJet (b.fill h)).value≠0)
    (hr : reciprocalExponent (totalJet (b.fill h)).value≤k*R+c) : InvOK h R (Tmpl.dv a b k c) :=
  ⟨ha,hb,hv,hr⟩

/-- `InvOK` of every inversion-free template. -/
def Tmpl.noInv : Tmpl → Bool
  | .const _ => true
  | .param => true
  | .hole _ => true
  | .neg a => a.noInv
  | .add a b => a.noInv && b.noInv
  | .mul a b => a.noInv && b.noInv
  | .inv _ _ _ => false

theorem invok_of_noInv (h : Nat → Expr) (R : Nat) : ∀ t : Tmpl, t.noInv=true → InvOK h R t
  | .const _, _ => trivial
  | .param, _ => trivial
  | .hole _, _ => trivial
  | .neg a, ht => invok_of_noInv h R a ht
  | .add a b, ht => by
      simp only [Tmpl.noInv,Bool.and_eq_true] at ht
      exact ⟨invok_of_noInv h R a ht.1,invok_of_noInv h R b ht.2⟩
  | .mul a b, ht => by
      simp only [Tmpl.noInv,Bool.and_eq_true] at ht
      exact ⟨invok_of_noInv h R a ht.1,invok_of_noInv h R b ht.2⟩

/-- All inversion obligations of a scalar side, from its five node facts. -/
theorem invok_scalar (h : Nat → Expr) (R : Nat) (b r A : Tmpl) (n e : T3)
    (hb : b.noInv=true) (hr : r.noInv=true) (hA : InvOK h R A)
    (hn : n.x.noInv=true ∧ n.y.noInv=true ∧ n.z.noInv=true)
    (he : e.x.noInv=true ∧ e.y.noInv=true ∧ e.z.noInv=true)
    (hDD : (totalJet (((tScalar b r A n e).D*(tScalar b r A n e).D).fill h)).value≠0 ∧
      reciprocalExponent (totalJet (((tScalar b r A n e).D*(tScalar b r A n e).D).fill h)).value≤2*R+2)
    (h2D : (totalJet ((2*(tScalar b r A n e).D).fill h)).value≠0 ∧
      reciprocalExponent (totalJet ((2*(tScalar b r A n e).D).fill h)).value≤1*R+2)
    (h1z : (totalJet ((1+(tScalar b r A n e).z).fill h)).value≠0 ∧
      reciprocalExponent (totalJet ((1+(tScalar b r A n e).z).fill h)).value≤0*R+3)
    (hZ : (totalJet ((tScalar b r A n e).Z.fill h)).value≠0 ∧
      reciprocalExponent (totalJet ((tScalar b r A n e).Z.fill h)).value≤0*R+3) :
    InvOK h R (tScalar b r A n e).normal.x ∧ InvOK h R (tScalar b r A n e).normal.y ∧
      InvOK h R (tScalar b r A n e).normal.z ∧ InvOK h R (tScalar b r A n e).slope := by
  have i := invok_of_noInv h R
  have hb' := i _ hb
  have hr' := i _ hr
  have hnx := i _ hn.1
  have hny := i _ hn.2.1
  have hnz := i _ hn.2.2
  have hex := i _ he.1
  have hey := i _ he.2.1
  have hez := i _ he.2.2
  have hu : InvOK h R Tmpl.param := trivial
  have hc : ∀ q : Rat, InvOK h R (Tmpl.const q) := fun _ => trivial
  have hq : InvOK h R (tEdgeQ e) := ⟨⟨⟨hex,hex⟩,⟨hey,hey⟩⟩,⟨⟨hu,hez⟩,hez⟩⟩
  have hK : InvOK h R (tEdgeK e n) := ⟨⟨hey,hnx⟩,⟨hex,hny⟩⟩
  have hD : InvOK h R (tScalar b r A n e).D := ⟨⟨hb',hA⟩,⟨⟨hr',hu⟩,hK⟩⟩
  have h4 : (totalJet ((4:Tmpl).fill h)).value≠0 ∧ reciprocalExponent (totalJet ((4:Tmpl).fill h)).value≤0*R+3 := by
    have e4 : (totalJet ((4:Tmpl).fill h)).value=4 := rfl
    rw [e4]
    refine ⟨by decide,recip_unit _ R ?_⟩
    unfold rabs; decide
  have hX : InvOK h R (tScalar b r A n e).X :=
    ⟨⟨⟨⟨⟨⟨hu,hr'⟩,hr'⟩,hq⟩,hnz⟩,hnz⟩,⟨⟨hD,hD⟩,hDD.1,hDD.2⟩⟩
  have hT : InvOK h R (tScalar b r A n e).T :=
    ⟨⟨hnz,⟨hc 2,hD⟩,h2D.1,h2D.2⟩,⟨hc 1,⟨hX,⟨hc 4,h4.1,h4.2⟩⟩⟩⟩
  have hz : InvOK h R (tScalar b r A n e).z := ⟨⟨⟨⟨⟨hq,hu⟩,hr'⟩,hr'⟩,hT⟩,hT⟩
  have h1z' : InvOK h R (1-(tScalar b r A n e).z) := ⟨hc 1,hz⟩
  have hmx : InvOK h R (e.y*n.z-Tmpl.param*e.z*n.y) := ⟨⟨hey,hnz⟩,⟨⟨hu,hez⟩,hny⟩⟩
  have hmy : InvOK h R (Tmpl.param*e.z*n.x-e.x*n.z) := ⟨⟨⟨hu,hez⟩,hnx⟩,⟨hex,hnz⟩⟩
  have hmz : InvOK h R (e.x*n.y-e.y*n.x) := ⟨⟨hex,hny⟩,⟨hey,hnx⟩⟩
  have hZ' : InvOK h R (tScalar b r A n e).Z := ⟨⟨h1z',hnz⟩,⟨⟨⟨⟨hc 2,hu⟩,hr'⟩,hT⟩,hmz⟩⟩
  have hden : InvOK h R (1+(tScalar b r A n e).z) := ⟨hc 1,hz⟩
  refine ⟨⟨⟨⟨h1z',hnx⟩,⟨⟨⟨hc 2,hr'⟩,hT⟩,hmx⟩⟩,⟨hden,h1z.1,h1z.2⟩⟩,
    ⟨⟨⟨h1z',hny⟩,⟨⟨⟨hc 2,hr'⟩,hT⟩,hmy⟩⟩,⟨hden,h1z.1,h1z.2⟩⟩,
    ⟨hZ',⟨hden,h1z.1,h1z.2⟩⟩,⟨⟨⟨hc 2,hT⟩,hA⟩,⟨hZ',hZ.1,hZ.2⟩⟩⟩

/-- All inversion obligations of the apex, from the slope and sum facts. -/
theorem invok_apex (h : Nat → Expr) (R : Nat) (p0 p1 p2 : T3) (s0 s1 s2 r : Tmpl)
    (hp : p0.x.noInv=true ∧ p0.y.noInv=true ∧ p0.z.noInv=true ∧ p1.x.noInv=true ∧ p1.y.noInv=true ∧
      p1.z.noInv=true ∧ p2.x.noInv=true ∧ p2.y.noInv=true ∧ p2.z.noInv=true) (hr : r.noInv=true)
    (h0 : InvOK h R s0) (h1 : InvOK h R s1) (h2 : InvOK h R s2)
    (f0 : (totalJet (s0.fill h)).value≠0 ∧ reciprocalExponent (totalJet (s0.fill h)).value≤0*R+3)
    (f1 : (totalJet (s1.fill h)).value≠0 ∧ reciprocalExponent (totalJet (s1.fill h)).value≤0*R+3)
    (f2 : (totalJet (s2.fill h)).value≠0 ∧ reciprocalExponent (totalJet (s2.fill h)).value≤0*R+3)
    (fS : (totalJet ((tInverseSum s0 s1 s2).fill h)).value≠0 ∧
      reciprocalExponent (totalJet ((tInverseSum s0 s1 s2).fill h)).value≤0*R+3) :
    InvOK h R (tApexOf p0 p1 p2 s0 s1 s2 r).x ∧ InvOK h R (tApexOf p0 p1 p2 s0 s1 s2 r).y ∧
      InvOK h R (tApexOf p0 p1 p2 s0 s1 s2 r).z := by
  have i := invok_of_noInv h R
  have hc : ∀ q : Rat, InvOK h R (Tmpl.const q) := fun _ => trivial
  have g0 : InvOK h R (tInverseSlope s0) := ⟨hc 1,h0,f0.1,f0.2⟩
  have g1 : InvOK h R (tInverseSlope s1) := ⟨hc 1,h1,f1.1,f1.2⟩
  have g2 : InvOK h R (tInverseSlope s2) := ⟨hc 1,h2,f2.1,f2.2⟩
  have hS : InvOK h R (tInverseSum s0 s1 s2) := ⟨⟨⟨hc 0,g0⟩,g1⟩,g2⟩
  have l0 : InvOK h R (tWeight s0 (tInverseSum s0 s1 s2)) := ⟨g0,hS,fS.1,fS.2⟩
  have l1 : InvOK h R (tWeight s1 (tInverseSum s0 s1 s2)) := ⟨g1,hS,fS.1,fS.2⟩
  have l2 : InvOK h R (tWeight s2 (tInverseSum s0 s1 s2)) := ⟨g2,hS,fS.1,fS.2⟩
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8⟩ := hp
  refine ⟨⟨⟨⟨⟨hc 0,⟨l0,i _ a0⟩⟩,⟨l1,i _ a3⟩⟩,⟨l2,i _ a6⟩⟩,hc 0⟩,
    ⟨⟨⟨⟨hc 0,⟨l0,i _ a1⟩⟩,⟨l1,i _ a4⟩⟩,⟨l2,i _ a7⟩⟩,hc 0⟩,
    ⟨⟨⟨⟨hc 0,⟨l0,i _ a2⟩⟩,⟨l1,i _ a5⟩⟩,⟨l2,i _ a8⟩⟩,⟨i _ hr,hS,fS.1,fS.2⟩⟩⟩

/-! ## Reference values of the scalar nodes -/

theorem scalar_node_facts (beta R : Rat) (A : Expr) (n e : E3) (Xb Xd : Nat)
    (hc : (totalJet n.z).value*(totalJet n.z).value=1) (hb : 0<beta) (hXb : 1≤(Xb:Rat)*beta)
    (hXA : 1≤(Xd:Rat)*rabs (totalJet A).value) :
    (totalJet ((scalar beta R A n e).D*(scalar beta R A n e).D)).value≠0 ∧
    reciprocalExponent (totalJet ((scalar beta R A n e).D*(scalar beta R A n e).D)).value≤
      2*bitLength (Xb*Xd)+2 ∧
    (totalJet (2*(scalar beta R A n e).D)).value≠0 ∧
    reciprocalExponent (totalJet (2*(scalar beta R A n e).D)).value≤1*bitLength (Xb*Xd)+2 ∧
    (totalJet (1+(scalar beta R A n e).z)).value≠0 ∧
    reciprocalExponent (totalJet (1+(scalar beta R A n e).z)).value≤0*bitLength (Xb*Xd)+3 ∧
    (totalJet (scalar beta R A n e).Z).value≠0 ∧
    reciprocalExponent (totalJet (scalar beta R A n e).Z).value≤0*bitLength (Xb*Xd)+3 := by
  obtain ⟨hD,_,_,hz,hZ,_,_⟩ := scalar_jets beta R A n e
  have hDv : (totalJet (scalar beta R A n e).D).value=beta*(totalJet A).value := by
    rw [hD]; simp [SectionB.StellarFirstJet.side,Jet.add,Jet.mul,Jet.constant,Jet.parameter] <;> grind
  have hzv : (totalJet (scalar beta R A n e).z).value=0 := by
    rw [hz]; simp [SectionB.StellarFirstJet.side,Jet.add,Jet.mul,Jet.constant,Jet.parameter] <;> grind
  have hZv : (totalJet (scalar beta R A n e).Z).value=(totalJet n.z).value := by
    rw [hZ]; simp [SectionB.StellarFirstJet.side,Jet.add,Jet.mul,Jet.neg,Jet.constant,Jet.parameter] <;> grind
  have hZv' : (totalJet (scalar beta R A n e).Z).value=(totalJet n.z).value := hZv
  obtain ⟨d,hd⟩ : ∃ d, (totalJet (scalar beta R A n e).D).value=d := ⟨_,rfl⟩
  rw [hd] at hDv
  have hrd : rabs d=beta*rabs (totalJet A).value := by
    rw [hDv]; exact rabs_mul_nonneg _ _ (Rat.le_of_lt hb)
  have hX : 1≤((Xb*Xd : Nat):Rat)*rabs d := by
    rw [hrd]
    have : ((Xb*Xd : Nat):Rat)*(beta*rabs (totalJet A).value)=((Xb:Rat)*beta)*((Xd:Rat)*rabs (totalJet A).value) := by
      push_cast; grind
    rw [this]; exact one_le_mul_rat _ _ hXb hXA
  have hd0 : d≠0 := by
    intro h0
    have h00 : rabs (0:Rat)=0 := by unfold rabs; simp
    rw [h0,h00,Rat.mul_zero] at hX; exact absurd hX (by decide)
  -- D*D
  have hDDv : (totalJet ((scalar beta R A n e).D*(scalar beta R A n e).D)).value=d*d := by
    rw [←hd]; rfl
  have h2Dv : (totalJet (2*(scalar beta R A n e).D)).value=2*d := by
    show (Jet.mul (Jet.constant 2) (totalJet (scalar beta R A n e).D)).value=2*d
    rw [←hd]; simp [Jet.mul,Jet.constant]
  have h1zv : (totalJet (1+(scalar beta R A n e).z)).value=1 := by
    show (Jet.add (Jet.constant 1) (totalJet (scalar beta R A n e).z)).value=1
    simp [Jet.add,Jet.constant,hzv] <;> grind
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hDDv]; exact fun h0 => hd0 (by rcases Rat.mul_eq_zero.mp h0 with h|h <;> exact h)
  · rw [hDDv]
    have hv : d*d≠0 := fun h0 => hd0 (by rcases Rat.mul_eq_zero.mp h0 with h|h <;> exact h)
    have h1 : 1≤(((Xb*Xd)*(Xb*Xd) : Nat):Rat)*rabs (d*d) := by
      rw [rabs_sq]
      have : (((Xb*Xd)*(Xb*Xd) : Nat):Rat)*(rabs d*rabs d)=
          (((Xb*Xd : Nat):Rat)*rabs d)*(((Xb*Xd : Nat):Rat)*rabs d) := by push_cast; grind
      rw [this]; exact one_le_mul_rat _ _ hX hX
    have := recip_le (d*d) _ hv h1
    have hs := bitLength_sq (Xb*Xd)
    omega
  · rw [h2Dv]; intro h0; apply hd0; grind
  · rw [h2Dv]
    have hv : 2*d≠0 := by intro h0; apply hd0; grind
    have h1 : 1≤((Xb*Xd : Nat):Rat)*rabs (2*d) := by
      rw [rabs_mul_nonneg 2 d (by decide)]
      have hn : (0:Rat)≤((Xb*Xd : Nat):Rat) := by exact_mod_cast Nat.zero_le _
      have := Rat.mul_le_mul_of_nonneg_left (show rabs d≤2*rabs d by have := rabs_nonneg d; grind) hn
      grind
    have := recip_le (2*d) _ hv h1
    omega
  · rw [h1zv]; decide
  · rw [h1zv]; exact recip_unit _ _ (by unfold rabs; decide)
  · rw [hZv']; intro h0; rw [h0] at hc; simp at hc
  · rw [hZv']; exact recip_unit _ _ (by rw [rabs_unit _ hc]; exact Rat.le_refl)

theorem one_le_inv (b : Rat) (h0 : 0<b) (h1 : b≤1) : 1≤rabs (1/b) := by
  have hd : (1:Rat)/b=b⁻¹ := by rw [Rat.div_def,Rat.one_mul]
  have hp : 0<b⁻¹ := Rat.inv_pos.mpr h0
  have hm : b⁻¹*b=1 := Rat.inv_mul_cancel _ (by grind)
  have hr : rabs (1/b)=b⁻¹ := by rw [hd]; unfold rabs; simp [Rat.le_of_lt hp]
  rw [hr]
  by_cases hlt : b⁻¹<1
  · have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt hp)
    have h2 : b⁻¹*b<1 := by
      have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hlt) (Rat.le_of_lt h0)
      grind
    grind
  · grind

/-- **Inversion budgets of one actual birth.** -/
theorem birth_invok (f : EFacet) (b : Birth) (Xb Xd : Nat) (hf : f.Good) (hb : PositiveBirth b)
    (hXb : 1≤(Xb:Rat)*b.b0 ∧ 1≤(Xb:Rat)*b.b1 ∧ 1≤(Xb:Rat)*b.b2)
    (hXd : 1≤(Xd:Rat)*rabs f.jet.det) :
    let H := facetHoles f b
    let R := bitLength (Xb*Xd)
    InvOK H R tArea ∧
    InvOK H R tApex.x ∧ InvOK H R tApex.y ∧ InvOK H R tApex.z ∧
    InvOK H R (tSide 0).normal.x ∧ InvOK H R (tSide 0).normal.y ∧ InvOK H R (tSide 0).normal.z ∧
    InvOK H R (tSide 1).normal.x ∧ InvOK H R (tSide 1).normal.y ∧ InvOK H R (tSide 1).normal.z ∧
    InvOK H R (tSide 2).normal.x ∧ InvOK H R (tSide 2).normal.y ∧ InvOK H R (tSide 2).normal.z := by
  intro H R
  have hc : (totalJet f.normal.z).value*(totalJet f.normal.z).value=1 := hf.2.2.2.2.1.1
  have hcr := rabs_unit _ hc
  have hA : InvOK H R tArea := by
    refine ⟨invok_of_noInv H R _ (by decide),trivial,?_,?_⟩
    · show (totalJet f.normal.z).value≠0
      intro h0; rw [h0] at hc; simp at hc
    · show reciprocalExponent (totalJet f.normal.z).value≤0*R+3
      exact recip_unit _ _ (by rw [hcr]; exact Rat.le_refl)
  have hAv : (totalJet (area f)).value=f.jet.det/(totalJet f.normal.z).value := by
    rw [area_jet,StellarHistoryJet.area_value]; rfl
  have hXA : 1≤(Xd:Rat)*rabs (totalJet (area f)).value := by
    rw [hAv]
    have : rabs (f.jet.det/(totalJet f.normal.z).value)=rabs f.jet.det := by
      rcases unit_cases _ hc with h1|h1 <;> rw [h1]
      · have : f.jet.det/(1:Rat)=f.jet.det := by grind
        rw [this]
      · have : f.jet.det/(-1:Rat)= -f.jet.det := by grind
        rw [this,rabs_neg]
    rw [this]; exact hXd
  obtain ⟨hb0,hb1,hb2,hsum⟩ := hb
  have i := invok_of_noInv H R
  have F0 := scalar_node_facts b.b0 b.relief (area f) f.normal (f.p2.sub f.p1) Xb Xd hc hb0 hXb.1 hXA
  have F1 := scalar_node_facts b.b1 b.relief (area f) f.normal (f.p0.sub f.p2) Xb Xd hc hb1 hXb.2.1 hXA
  have F2 := scalar_node_facts b.b2 b.relief (area f) f.normal (f.p1.sub f.p0) Xb Xd hc hb2 hXb.2.2 hXA
  have S0 := invok_scalar H R (tB 0) tRel tArea tN (tP2.sub tP1) (by decide) (by decide) hA
    ⟨by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide⟩
    ⟨F0.1,F0.2.1⟩ ⟨F0.2.2.1,F0.2.2.2.1⟩ ⟨F0.2.2.2.2.1,F0.2.2.2.2.2.1⟩ ⟨F0.2.2.2.2.2.2.1,F0.2.2.2.2.2.2.2⟩
  have S1 := invok_scalar H R (tB 1) tRel tArea tN (tP0.sub tP2) (by decide) (by decide) hA
    ⟨by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide⟩
    ⟨F1.1,F1.2.1⟩ ⟨F1.2.2.1,F1.2.2.2.1⟩ ⟨F1.2.2.2.2.1,F1.2.2.2.2.2.1⟩ ⟨F1.2.2.2.2.2.2.1,F1.2.2.2.2.2.2.2⟩
  have S2 := invok_scalar H R (tB 2) tRel tArea tN (tP1.sub tP0) (by decide) (by decide) hA
    ⟨by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide⟩
    ⟨F2.1,F2.2.1⟩ ⟨F2.2.2.1,F2.2.2.2.1⟩ ⟨F2.2.2.2.2.1,F2.2.2.2.2.2.1⟩ ⟨F2.2.2.2.2.2.2.1,F2.2.2.2.2.2.2.2⟩
  have hv : b.Valid := positive_valid b ⟨hb0,hb1,hb2,hsum⟩
  obtain ⟨r0,r1,r2⟩ := slope_references f b hf hv
  have le0 : b.b0≤1 := by grind
  have le1 : b.b1≤1 := by grind
  have le2 : b.b2≤1 := by grind
  have slopeFact : ∀ (s : Expr) (bb : Rat), 0<bb → bb≤1 → (totalJet s).value=1/bb →
      (totalJet s).value≠0 ∧ reciprocalExponent (totalJet s).value≤0*R+3 := by
    intro s bb h0 h1 hs
    rw [hs]
    refine ⟨?_,recip_unit _ _ (one_le_inv bb h0 h1)⟩
    have := one_le_inv bb h0 h1
    intro hz
    have h00 : rabs (0:Rat)=0 := by unfold rabs; simp
    rw [hz,h00] at this; exact absurd this (by decide)
  have hS : (totalJet (inverseSum (side0 f b).slope (side1 f b).slope (side2 f b).slope)).value=1 := by
    rw [inverseSum_jet]
    exact (SectionB.StellarBirthJet.weight_references _ _ _ b.b0 b.b1 b.b2 r0 r1 r2 hsum).1
  have fS : (totalJet (inverseSum (side0 f b).slope (side1 f b).slope (side2 f b).slope)).value≠0 ∧
      reciprocalExponent (totalJet (inverseSum (side0 f b).slope (side1 f b).slope (side2 f b).slope)).value≤0*R+3 := by
    rw [hS]; exact ⟨by decide,recip_unit _ _ (by unfold rabs; decide)⟩
  have AP := invok_apex H R tP0 tP1 tP2 (tSide 0).slope (tSide 1).slope (tSide 2).slope tRel
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩ (by decide)
    S0.2.2.2 S1.2.2.2 S2.2.2.2 (slopeFact _ _ hb0 le0 r0) (slopeFact _ _ hb1 le1 r1)
    (slopeFact _ _ hb2 le2 r2) fS
  exact ⟨hA,AP.1,AP.2.1,AP.2.2,S0.1,S0.2.1,S0.2.2.1,S1.1,S1.2.1,S1.2.2.1,S2.1,S2.2.1,S2.2.2.1⟩

end ConvexUnfolding.SectionI.Con
