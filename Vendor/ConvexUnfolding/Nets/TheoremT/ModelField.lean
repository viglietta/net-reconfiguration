module

public import ConvexUnfolding.Nets.Fibers.StrainDecomposition
public import ConvexUnfolding.Nets.Tables.NominalStrain
public import ConvexUnfolding.Nets.TheoremT.SelectorBinding

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The actual field determines its exterior-model coefficients

For any field with the actual exterior height strain, rotation and translation
coefficients are explicitly constructed and their `Ext.fieldAt` values equal
the supplied field at every corner. No coefficient-correctness premise is used.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

def modelCoefficients (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (U : Nat → Fin 3 → Q2) (q : Nat) : Rat × Q2 :=
  let L := layoutOf P N e
  let t := nominalLayout P N e q
  let om := SectionJ.Fib.strainRotation t (U q) (capG P H N L q)
  (om,sub2 (sub2 (U q 0) (capS P H N L q t.a)) (scale2 om (J2 t.a)))

theorem model_layout_nondegenerate (P : Nat → Q2) (N : Nat) (e : List Bool)
    (hP : FootprintAt P N) (hd : decode N e=true) (q : Nat) (hq : q<1797) :
    Nondegenerate (nominalLayout P N e q) := layout_det_ne P N e hP hd q hq

theorem model_gradient_dot (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (hP : FootprintAt P N) (hd : decode N e=true) (q : Nat) (hq : q<1797) (k l : Fin 3) :
    dot (capG P H N (layoutOf P N e) q)
      (sub (corner (nominalLayout P N e q) l) (corner (nominalLayout P N e q) k))=
      nominalHeight P H N e q l-nominalHeight P H N e q k := by
  have h := HGT.gradient_dot_corners (lP P N (layoutOf P N e)) (lH H N (layoutOf P N e))
    (lface (layoutOf P N e) q) (layout_det_ne P N e hP hd q hq) k.val l.val k.isLt l.isLt
  simpa only [nominalLayout_corner,nominalHeight,capG,dot,sub,dot2,sub2] using h

/-- The constructed coefficients reproduce every corner of the actual field. -/
theorem model_coefficients_corners (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (hP : FootprintAt P N) (hd : decode N e=true) (U : Nat → Fin 3 → Q2)
    (hs : FieldStrain 1797 (nominalLayout P N e) (nominalHeight P H N e) 0 U)
    (q : Nat) (hq : q<1797) (k : Fin 3) :
    fieldAt P H N (layoutOf P N e) q (modelCoefficients P H N e U q)
      (corner (nominalLayout P N e q) k)=U q k := by
  have h := SectionJ.Fib.field_strain_difference 1797 (nominalLayout P N e)
    (nominalHeight P H N e) U (capG P H N (layoutOf P N e))
    (model_layout_nondegenerate P N e hP hd) hs (model_gradient_dot P H N e hP hd) q hq 0 k
  have hm := SectionJ.Fib.gradientModel_sub (capG P H N (layoutOf P N e) q)
    (nominalLayout P N e q).a (corner (nominalLayout P N e q) k)
  have h0 : corner (nominalLayout P N e q) (0:Fin 3)=(nominalLayout P N e q).a := rfl
  rw [h0] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have hm1 := congrArg Prod.fst hm
  have hm2 := congrArg Prod.snd hm
  apply Prod.ext <;>
    simp only [modelCoefficients,fieldAt,capS,SectionJ.Fib.gradientModel,
      sub,add,smul,J,dot,sub2,add2,scale2,J2,dot2] at h1 h2 hm1 hm2 ⊢ <;> grind

theorem model_coefficients_at_label (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (hP : FootprintAt P N) (hd : decode N e=true) (U : Nat → Fin 3 → Q2)
    (hs : FieldStrain 1797 (nominalLayout P N e) (nominalHeight P H N e) 0 U)
    (q : Nat) (hq : q<1797) (k : Fin 3) :
    fieldAt P H N (layoutOf P N e) q (modelCoefficients P H N e U q)
      (lP P N (layoutOf P N e) (HGT.corner (lface (layoutOf P N e) q) k.val))=U q k := by
  rw [←nominalLayout_corner]
  exact model_coefficients_corners P H N e hP hd U hs q hq k

theorem model_capS_equal (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (hP : FootprintAt P N) (hd : decode N e=true) (q : Nat) (hq : q<1797) (k l : Fin 3)
    (hh : nominalHeight P H N e q k=nominalHeight P H N e q l) :
    capS P H N (layoutOf P N e) q (corner (nominalLayout P N e q) l)=
      capS P H N (layoutOf P N e) q (corner (nominalLayout P N e q) k) := by
  have h := model_gradient_dot P H N e hP hd q hq k l
  rw [hh] at h
  simp only [dot,sub] at h
  apply Prod.ext <;> simp only [capS,scale2,dot2] <;> grind

/-- Two values of the actual port field determine the required root coefficient. -/
theorem model_coefficients_of_port (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (hP : FootprintAt P N) (hd : decode N e=true) (U : Nat → Fin 3 → Q2)
    (hs : FieldStrain 1797 (nominalLayout P N e) (nominalHeight P H N e) 0 U)
    (q : Nat) (hq : q<1797) (k l : Fin 3) (hkl : k≠l)
    (hh : nominalHeight P H N e q k=nominalHeight P H N e q l) (phi : Rat × Q2)
    (hk : U q k=phaseAt phi (corner (nominalLayout P N e q) k))
    (hl : U q l=phaseAt phi (corner (nominalLayout P N e q) l)) :
    modelCoefficients P H N e U q=(phi.1,sub2 phi.2
      (capS P H N (layoutOf P N e) q (corner (nominalLayout P N e q) k))) := by
  have hn := hingeView_nondegenerate (nominalLayout P N e q) k l hkl
    (model_layout_nondegenerate P N e hP hd q hq)
  have he := hinge_length_nonzero _ _ _ hn
  apply root_coefficients_of_port P H N (layoutOf P N e) q _ phi
    (corner (nominalLayout P N e q) k) (corner (nominalLayout P N e q) l)
  · simpa only [hingeView,dot2,sub2,sq,dot,sub] using he
  · exact model_capS_equal P H N e hP hd q hq k l hh
  · rw [model_coefficients_corners P H N e hP hd U hs q hq k]
    exact hk
  · rw [model_coefficients_corners P H N e hP hd U hs q hq l]
    exact hl

#print axioms model_coefficients_corners
#print axioms model_coefficients_of_port
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
