module

public import ConvexUnfolding.Nets.Tables.H1Crossing
public import ConvexUnfolding.Nets.TheoremT.CorTBridge

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

In the hub template face 2 is read as (4,3,0), and face 38 as (3,14,15).
All tested positions are individual corners, so unit barycentric weights
suffice. The two transverse displacement tests and the fixed angle between the
two spokes give a proper crossing in the actual finite-height development.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.TheoremT

theorem h1_hub_crossing_rows (F : Nat) (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (Adm : Rat × Rat × Rat → Prop) (C Γ : Rat) (hT : CorTF F X Lay V Adm C Γ)
    (f g : Nat) (hf : f<F) (hg : g<F) (hne : f≠g)
    (h0 : Adm H2W.e0) (h1 : Adm H2W.e1) (h2 : Adm H2W.e2)
    (hgl : (Lay f).b=(Lay g).a)
    (hF : C<orient (Lay f).a (Lay f).b (Lay f).c)
    (hG : C<orient (Lay g).a (Lay g).b (Lay g).c)
    (hfar : C<orient (Lay g).a (Lay f).a (Lay g).b)
    (h4 : Γ < -det (sub (Lay f).a (Lay g).a) (sub (V g 0) (V f 1)))
    (h14 : Γ < -det (sub (Lay g).b (Lay g).a) (sub (V g 0) (V f 1))) :
    OverlapWitness F X := by
  have pos (i j a b c) (hi : i<F) (hj : j<F) (ha : Adm a) (hb : Adm b) (hc : Adm c)
      (h : C<orient (carry (Lay i) a) (carry (Lay i) b) (carry (Lay j) c)) :
      0<orient (carry (X i) a) (carry (X i) b) (carry (X j) c) := by
    rw [←H2W.dval_orient] at h ⊢
    exact hT.1 i j a b c hi hj ha hb hc h
  have tan (i j a b c) (hi : i<F) (hj : j<F) (ha : Adm a) (hb : Adm b) (hc : Adm c)
      (h : orient (carry (Lay i) a) (carry (Lay i) b) (carry (Lay j) c)=0)
      (h' : Γ<D1val Lay V i j a b c) :
      0<orient (carry (X i) a) (carry (X i) b) (carry (X j) c) := by
    rw [←H2W.dval_orient] at h ⊢
    exact hT.2 i j a b c hi hj ha hb hc h h'
  have ccw (i : Nat) (hi : i<F) (h : C<orient (Lay i).a (Lay i).b (Lay i).c) :
      Counterclockwise (X i) := by
    change 0 < orient (X i).a (X i).b (X i).c
    have hp := pos i i H2W.e0 H2W.e1 H2W.e2 hi hi h0 h1 h2
    simpa only [H2W.carry_e0,H2W.carry_e1,H2W.carry_e2] using hp (by
      simpa only [H2W.carry_e0,H2W.carry_e1,H2W.carry_e2] using h)
  have crf := tan f g H2W.e0 H2W.e1 H2W.e0 hf hg h0 h1 h0
  have crg := tan g f H2W.e0 H2W.e1 H2W.e1 hg hf h0 h1 h1
  simp only [H2W.carry_e0,H2W.carry_e1,D1val,cornerTri] at crf crg
  have f0 : orient (Lay f).a (Lay f).b (Lay g).a=0 := by rw [hgl]; unfold orient; grind
  have g0 : orient (Lay g).a (Lay g).b (Lay f).b=0 := by rw [hgl]; unfold orient; grind
  have f1 : det (sub (V f 1) (V f 0)) (sub (Lay g).a (Lay f).a) +
      det (sub (Lay f).b (Lay f).a) (sub (V g 0) (V f 0)) =
      -det (sub (Lay f).a (Lay g).a) (sub (V g 0) (V f 1)) := by rw [hgl]; unfold det sub; grind
  have g1 : det (sub (V g 1) (V g 0)) (sub (Lay f).b (Lay g).a) +
      det (sub (Lay g).b (Lay g).a) (sub (V f 1) (V g 0)) =
      -det (sub (Lay g).b (Lay g).a) (sub (V g 0) (V f 1)) := by rw [hgl]; unfold det sub; grind
  have rf := crf f0 (f1.symm ▸ h4)
  have rg := crg g0 (g1.symm ▸ h14)
  have f2 := pos f g H2W.e1 H2W.e0 H2W.e1 hf hg h1 h0 h1
  have g2 := pos g f H2W.e1 H2W.e0 H2W.e0 hg hf h1 h0 h0
  simp only [H2W.carry_e0,H2W.carry_e1] at f2 g2
  have far1 := f2 (hgl.symm ▸ hfar)
  have cyc : orient (Lay g).b (Lay g).a (Lay f).a=orient (Lay g).a (Lay f).a (Lay g).b := by
    unfold orient; grind
  have far2 := g2 (cyc.symm ▸ hfar)
  have neg (a b c : Point Rat) (h : 0<orient b a c) : orient a b c<0 := by unfold orient at *; grind
  obtain ⟨p,pi,pj⟩ := h1_crossing_interiors (X f) (X g) (ccw f hf hF) (ccw g hg hG)
    rf (neg _ _ _ far1) (neg _ _ _ far2) rg
  exact ⟨f,g,p,hf,hg,hne,pi,pj⟩

end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_hub_crossing_rows
