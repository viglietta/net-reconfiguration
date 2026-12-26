module

public import ConvexUnfolding.Nets.Unfoldings.MaskRigidity
public import ConvexUnfolding.Nets.Fibers.SourcePatchLabels
public import ConvexUnfolding.Nets.Fibers.ScoreSrcPos
public import ConvexUnfolding.Nets.Fibers.RefG4

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Flat source-fan hinges in the literal reference coordinates

The proof is uniform in the number
of sources. Only the three possible source-edge types are distinguished.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development.SourceFlat

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.MaskPermutation
  ConvexUnfolding.SectionG.SourcePatchLabels ConvexUnfolding.SectionG.SourcePatchDual

def prevLabel (i : Nat) : Nat := if i=0 then 2 else 284+i
def face (N : Nat) (P : Nat → Point Rat) (f : Nat) : Triangle Rat :=
  let t := gen 2 285 N f
  ⟨P t.1,P t.2.1,P t.2.2⟩

theorem face_left (N : Nat) (P : Nat → Point Rat) (i : Nat) (hi : i<N) :
    face N P (2*i)=⟨P (prevLabel i),P 0,P (285+i)⟩ := by
  simp only [face,gen,show 2*i≠2*N by omega,ite_false,show (2*i)%2=0 by omega,ite_true,
    show (2*i)/2=i by omega]
  unfold prevLabel
  split <;> simp_all <;> congr 2 <;> omega

theorem face_right (N : Nat) (P : Nat → Point Rat) (i : Nat) (hi : i<N) :
    face N P (2*i+1)=⟨P 1,P (prevLabel i),P (285+i)⟩ := by
  simp only [face,gen,show 2*i+1≠2*N by omega,ite_false,
    show ¬(2*i+1)%2=0 by omega,show (2*i+1)/2=i by omega]
  unfold prevLabel
  split <;> simp_all <;> congr 2 <;> omega

theorem face_base (N : Nat) (P : Nat → Point Rat) (hN : 0<N) :
    face N P (2*N)=⟨P 0,P 1,P (284+N)⟩ := by
  simp only [face,gen,ite_true,show N≠0 by omega,ite_false]
  congr 2 <;> omega

theorem prev_next (i : Nat) : prevLabel (i+1)=285+i := by
  unfold prevLabel
  rw [ite_eq_right (by omega)]
  omega

theorem face_positive (N : Nat) (P : Nat → Point Rat) (hN : 0<N)
    (h0 : P 0=(0,0)) (h1 : P 1=(1,0))
    (hd : ∀ i, i<N → ∃ u v : Rat, P (prevLabel i)=(1/2,u) ∧
      P (285+i)=(1/2,v) ∧ 0<v ∧ v<u)
    (f : Nat) (hf : f≤2*N) : 0<orient (face N P f).a (face N P f).b (face N P f).c := by
  by_cases hb : f=2*N
  · rw [hb,face_base N P hN]
    obtain ⟨u,v,_,hv,hvp,_⟩ := hd (N-1) (by omega)
    have he : 285+(N-1)=284+N := by omega
    rw [he] at hv
    simp only [h0,h1,hv]
    unfold orient
    grind
  · have hi : f/2<N := by omega
    obtain ⟨u,v,hu,hv,hvp,hvu⟩ := hd (f/2) hi
    by_cases hp : f%2=0
    · have he : f=2*(f/2) := by omega
      rw [he]
      rw [face_left N P (f/2) hi]
      simp only [h0,hu,hv]
      unfold orient
      grind
    · have he : f=2*(f/2)+1 := by omega
      rw [he]
      rw [face_right N P (f/2) hi]
      simp only [h1,hu,hv]
      unfold orient
      grind

/-- Each actual source edge joins two opposite, exactly glued flat triangles. -/
theorem hinge_corners (N : Nat) (P : Nat → Point Rat)
    (h0 : P 0=(0,0)) (h1 : P 1=(1,0))
    (hd : ∀ i, i<N → ∃ u v : Rat, P (prevLabel i)=(1/2,u) ∧
      P (285+i)=(1/2,v) ∧ 0<v ∧ v<u)
    (i k : Nat) (hi : i<N) (hk : k<3) :
    let f := (patchEnds N i k).1
    let g := (patchEnds N i k).2
    ∃ a b c d : Fin 3, a≠b ∧ c≠d ∧
      corner (face N P f) a=corner (face N P g) c ∧
      corner (face N P f) b=corner (face N P g) d ∧
      Opposite (corner (face N P f) a) (corner (face N P f) b)
        (corner (face N P f) (remaining a b)) (corner (face N P g) (remaining c d)) := by
  obtain ⟨u,v,hpu,hpv,hvp,hvu⟩ := hd i hi
  have hkl : k=0 ∨ k=1 ∨ k=2 := by omega
  rw [patchEnds_explicit N i k hi]
  rcases hkl with rfl | rfl | rfl
  · simp only [ite_true]
    rw [face_left N P i hi,face_right N P i hi]
    refine ⟨0,2,1,2,by decide,by decide,rfl,rfl,?_⟩
    simp [corner,remaining,hpu,hpv,h0,h1]
    unfold Opposite orient
    grind
  · simp only [show ¬(1:Nat)=0 by decide,ite_false,ite_true]
    rw [face_left N P i hi]
    by_cases hn : i+1<N
    · rw [show 2*i+2=2*(i+1) by omega,face_left N P (i+1) hn,prev_next]
      obtain ⟨u',v',hpu',hpv',hvp',hvu'⟩ := hd (i+1) hn
      rw [prev_next,hpv] at hpu'
      have huv : u'=v := (congrArg Prod.snd hpu').symm
      subst u'
      refine ⟨1,2,1,0,by decide,by decide,rfl,rfl,?_⟩
      simp [corner,remaining,hpu,hpv,hpv',h0,h1]
      unfold Opposite orient
      grind
    · rw [show 2*i+2=2*N by omega,face_base N P (by omega)]
      have hl : 284+N=285+i := by omega
      rw [hl]
      refine ⟨1,2,0,2,by decide,by decide,rfl,rfl,?_⟩
      simp [corner,remaining,hpu,hpv,h0,h1]
      unfold Opposite orient
      grind
  · simp only [show ¬(2:Nat)=0 by decide,show ¬(2:Nat)=1 by decide,ite_false]
    rw [face_right N P i hi]
    by_cases hn : i+1<N
    · rw [ite_eq_left hn,show 2*i+3=2*(i+1)+1 by omega,face_right N P (i+1) hn,prev_next]
      obtain ⟨u',v',hpu',hpv',hvp',hvu'⟩ := hd (i+1) hn
      rw [prev_next,hpv] at hpu'
      have huv : u'=v := (congrArg Prod.snd hpu').symm
      subst u'
      refine ⟨0,2,0,1,by decide,by decide,rfl,rfl,?_⟩
      simp [corner,remaining,hpu,hpv,hpv',h0,h1]
      unfold Opposite orient
      grind
    · rw [ite_eq_right hn,face_base N P (by omega)]
      have hl : 284+N=285+i := by omega
      rw [hl]
      refine ⟨0,2,1,2,by decide,by decide,rfl,rfl,?_⟩
      simp [corner,remaining,hpu,hpv,h0,h1]
      unfold Opposite orient
      grind

#print axioms hinge_corners
#print axioms face_positive

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
  ConvexUnfolding.SectionC ConvexUnfolding.SectionC.SourcePlacement

theorem reference_roots (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) :
    Ext.refP o 0=(0,0) ∧ Ext.refP o 1=(1,0) ∧ Ext.refP o 2=(1/2,rootY) := by
  rw [Fib.RG4.refP_pt H x src hx o hr 0 (by decide),
    Fib.RG4.refP_pt H x src hx o hr 1 (by decide),
    Fib.RG4.refP_pt H x src hx o hr 2 (by decide)]
  decide +kernel

/-- All source heights and strict vertical orders are those of the fixed output. -/
theorem reference_descends (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) :
    ∀ i, i<srcN x → ∃ u v : Rat, Ext.refP o (prevLabel i)=(1/2,u) ∧
      Ext.refP o (285+i)=(1/2,v) ∧ 0<v ∧ v<u := by
  have hro : referenceOf Con.relief x (SectionB.FiniteSchedule.compressionBits (H x))
      (1/DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x)))=some o := hr
  obtain ⟨_,_,hlen,_,hN,_,_,hT,_⟩ := Con.source_link x src hx _ _ o hro
  intro i hi
  have hi' : i<o.compiled.weights.length := by omega
  let N := o.compiled.weights.length
  let T := o.compiled.target
  let L := SectionB.FiniteSchedule.compressionBits (H x)
  refine ⟨previousY N T L i,sourceY N T L i,?_,?_,
    (sourceY_bounds N T L i hN hT hi').1,sourceY_below_previous N T L i hN hT hi'⟩
  · unfold prevLabel previousY
    by_cases hz : i=0
    · simp only [hz,ite_true]
      exact (reference_roots H x src hx o hr).2.2
    · simp only [hz,ite_false]
      have hs := Fib.SPos.refP_source H x src hx o hr (i-1) (by omega)
      rw [literalSourceY_eq] at hs
      have he : 285+(i-1)=284+i := by omega
      rw [he] at hs
      exact hs
  · simpa only [literalSourceY_eq] using Fib.SPos.refP_source H x src hx o hr i hi'

theorem reference_source_positive (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (f : Nat) (hf : f≤2*srcN x) :
    0<orient (face (srcN x) (Ext.refP o) f).a (face (srcN x) (Ext.refP o) f).b
      (face (srcN x) (Ext.refP o) f).c :=
  face_positive _ _ (Val.srcN_pos x src hx) (reference_roots H x src hx o hr).1
    (reference_roots H x src hx o hr).2.1 (reference_descends H x src hx o hr) f hf

theorem reference_source_hinges (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (i k : Nat) (hi : i<srcN x) (hk : k<3) :
    let f := (patchEnds (srcN x) i k).1
    let g := (patchEnds (srcN x) i k).2
    ∃ a b c d : Fin 3, a≠b ∧ c≠d ∧
      corner (face (srcN x) (Ext.refP o) f) a=corner (face (srcN x) (Ext.refP o) g) c ∧
      corner (face (srcN x) (Ext.refP o) f) b=corner (face (srcN x) (Ext.refP o) g) d ∧
      Opposite (corner (face (srcN x) (Ext.refP o) f) a) (corner (face (srcN x) (Ext.refP o) f) b)
        (corner (face (srcN x) (Ext.refP o) f) (remaining a b))
        (corner (face (srcN x) (Ext.refP o) g) (remaining c d)) :=
  hinge_corners _ _ (reference_roots H x src hx o hr).1 (reference_roots H x src hx o hr).2.1
    (reference_descends H x src hx o hr) i k hi hk

#print axioms reference_source_hinges
#print axioms reference_source_positive
end ConvexUnfolding.SectionJ.Development.SourceFlat
