module

public import ConvexUnfolding.Nets.TheoremT.Corners
public import ConvexUnfolding.Nets.TheoremT.FirstOrder

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Theorem T: the explicit field `tfield` has the strains of the reference heights

Module `ConvexUnfolding.Nets.TheoremT.Strain`, namespace `ConvexUnfolding.SectionI.TheoremT`.

For a layout face with ratio `z`, hinge vector `h` and corner heights `H₀, H₁, H₂`, the *first-order ratio
equations* (`RatioEqs`) are the two real equations

  `2|h|²·⟨z, η⟩ = (H₂−H₀)² − |z|²(H₁−H₀)²`,  `2|h|²·⟨z−1, η⟩ = (H₂−H₁)² − |z−1|²(H₁−H₀)²`

(`⟨a, b⟩ = Re(ā b) = dot a b`). They say that `η` is the first-order change of the ratio of the face
of the surface with heights `√t·H`: they are the first-order terms of the squared lengths of the two edges
leaving the apex. They determine `η` uniquely when the face is nondegenerate.

Proved (over `ℚ`, exact identities):

* `strain_identity`: `2⟨εh, εhS + cηh⟩ + κ|εh|² = |ε|²|h|²(2 Re S + κ) + c·2|h|²⟨ε, η⟩`;
* `face_edge`: under `RatioEqs` and the hinge condition `|h|²(2 Re S + κ) = (H₁−H₀)²`, every edge `l → r`
  of the face satisfies `|ε|²|h|²(2 Re S + κ) + (ind r − ind l)·2|h|²⟨ε, η⟩ = (H_r − H_l)²`,
  `ε = edgeFactor z l r`;
* `hinge_condition`: the hinge condition propagates from parents to children (heights glued along
  hinges), starting from `κ = (H₁−H₀)²/|h₀|²` at the root;
* **`tfield_strain`**: `FieldStrain F Lay Hgt κ tfield` with that `κ`;
* **`tfield_firstOrder`**: `dilate κ Lay tfield` is a first-order field of the tree in FHT's sense
  (`FirstOrderField`, glued, `M_f = g g ᵀ/2`), so by `FirstOrder.D1_of_scaled`
  `D1_FHT = D1(tfield) + κ·D0` for every first-order field of the tree.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.SectionI.PropW

/-- The two first-order ratio equations of one face. -/
def RatioEqs (z η h : Point Rat) (H0 H1 H2 : Rat) : Prop :=
  2*sq h*dot z η=(H2-H0)*(H2-H0)-sq z*((H1-H0)*(H1-H0)) ∧
  2*sq h*dot (sub z one) η=(H2-H1)*(H2-H1)-sq (sub z one)*((H1-H0)*(H1-H0))

theorem strain_identity (ε h S η : Point Rat) (cc κ : Rat) :
    2*dot (cmul ε h) (add (cmul ε (cmul h S)) (smul cc (cmul η h)))+κ*sq (cmul ε h)=
      sq ε*(sq h*(2*S.1+κ))+cc*(2*sq h*dot ε η) := by
  simp only [sq, dot, cmul, hinge, add, smul]; grind

theorem face_edge (z η h S : Point Rat) (κ : Rat) (Hk : Fin 3 → Rat)
    (hsc : sq h*(2*S.1+κ)=(Hk 1-Hk 0)*(Hk 1-Hk 0)) (he : RatioEqs z η h (Hk 0) (Hk 1) (Hk 2))
    (l r : Fin 3) :
    sq (edgeFactor z l r)*(sq h*(2*S.1+κ))+(ind r-ind l)*(2*sq h*dot (edgeFactor z l r) η)=
      (Hk r-Hk l)*(Hk r-Hk l) := by
  obtain ⟨e1, e2⟩ := he
  rw [hsc]
  have hl : l.val=0 ∨ l.val=1 ∨ l.val=2 := by omega
  have hr : r.val=0 ∨ r.val=1 ∨ r.val=2 := by omega
  rcases hl with hl | hl | hl <;> rcases hr with hr | hr | hr <;>
    (rw [show l=⟨_, l.isLt⟩ from rfl, show r=⟨_, r.isLt⟩ from rfl]; simp only [hl, hr]) <;>
    simp only [edgeFactor, cornerZ, ind] <;> simp <;>
    (simp only [sq, dot, sub, one] at e1 e2 ⊢; grind)

section Tree
variable (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
  (Lay : Nat → Triangle Rat) (z η : Nat → Point Rat) (Hgt : Nat → Fin 3 → Rat)

/-- The dilation coefficient forced by the root hinge. -/
def kappaRoot : Rat := (Hgt 0 1-Hgt 0 0)*(Hgt 0 1-Hgt 0 0)/sq (hingeVec Lay 0)

theorem dot_cmul_self (w ζ : Point Rat) : dot w (cmul w ζ)=sq w*ζ.1 := by
  simp only [dot, sq, cmul, hinge]; grind

/-- **The hinge condition propagates along the tree.** -/
theorem hinge_condition (hp : ∀ i, 0<i → parent i<i)
    (htL : TreeGlued F parent left right Lay) (hzL : ∀ i, i<F → HasRatio (Lay i) (z i))
    (hw : ∀ i, 0<i → i<F → sq (wf parent left right z i)≠0)
    (hHg : ∀ i, 0<i → i<F → Hgt i 0=Hgt (parent i) (left i) ∧ Hgt i 1=Hgt (parent i) (right i))
    (hh0 : sq (hingeVec Lay 0)≠0)
    (hR : ∀ i, i<F → RatioEqs (z i) (η i) (hingeVec Lay i) (Hgt i 0) (Hgt i 1) (Hgt i 2)) :
    ∀ i, i<F → sq (hingeVec Lay i)*(2*(Sf F parent left right z η i).1+kappaRoot Lay Hgt)=
      (Hgt i 1-Hgt i 0)*(Hgt i 1-Hgt i 0) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases h0 : i=0
    · subst h0
      have e : Sf F parent left right z η 0=(0,0) := by unfold Sf; rw [anc_zero]; rfl
      rw [e]
      unfold kappaRoot
      have k := Rat.mul_inv_cancel (sq (hingeVec Lay 0)) hh0
      simp only [Rat.div_def]
      generalize sq (hingeVec Lay 0)=A at *
      generalize (Hgt 0 1-Hgt 0 0)*(Hgt 0 1-Hgt 0 0)=B
      grind
    have hi0 : 0<i := by omega
    have hpi := hp i hi0
    have hpF : parent i<F := by omega
    have ihp := ih (parent i) hpi hpF
    have hfe := face_edge (z (parent i)) (η (parent i)) (hingeVec Lay (parent i)) (Sf F parent left right z η (parent i))
      (kappaRoot Lay Hgt) (Hgt (parent i)) ihp (hR (parent i) hpF) (left i) (right i)
    have hrec := hinge_recurrence F parent left right Lay z htL hzL i hi0 hi
    have hS : Sf F parent left right z η i=
        add (zetaF F parent left right z η i) (Sf F parent left right z η (parent i)) := by
      unfold Sf; rw [anc_succ parent hp i hi0, List.map_cons, csum_cons]
    have hz := cmul_zetaF F parent left right z η hw i hi0 hi
    have hd := dot_cmul_self (wf parent left right z i) (zetaF F parent left right z η i)
    rw [hz] at hd
    obtain ⟨hg0, hg1⟩ := hHg i hi0 hi
    rw [hg0, hg1, ← hfe, hS, hrec, sq_cmul]
    have ew : edgeFactor (z (parent i)) (left i) (right i)=wf parent left right z i := rfl
    rw [ew]
    have ecz : ind (right i)-ind (left i)=czf left right i := rfl
    rw [ecz]
    revert hd
    generalize zetaF F parent left right z η i=ζ
    generalize Sf F parent left right z η (parent i)=S
    generalize wf parent left right z i=w
    generalize czf left right i=c
    intro hd
    have e1 : dot w (smul c (η (parent i)))=c*dot w (η (parent i)) := by
      simp only [dot, smul]; grind
    rw [e1] at hd
    simp only [add]
    generalize dot w (η (parent i))=dw at *
    generalize sq w=W at *
    generalize sq (hingeVec Lay (parent i))=P
    grind

theorem tfield_sub (i : Nat) (k l : Fin 3) :
    sub (tfield F parent left right Lay z η i l) (tfield F parent left right Lay z η i k)=
      add (cmul (edgeFactor (z i) k l) (cmul (hingeVec Lay i) (Sf F parent left right z η i)))
        (smul (ind l-ind k) (cmul (η i) (hingeVec Lay i))) := by
  unfold tfield pieceV edgeFactor
  simp only [add, sub, smul, cmul, hinge]; apply Prod.ext <;> simp only [] <;> grind

/-- **`tfield` has the strains of the reference heights (dilation coefficient `kappaRoot`).** -/
theorem tfield_strain (hp : ∀ i, 0<i → parent i<i)
    (htL : TreeGlued F parent left right Lay) (hzL : ∀ i, i<F → HasRatio (Lay i) (z i))
    (hw : ∀ i, 0<i → i<F → sq (wf parent left right z i)≠0)
    (hHg : ∀ i, 0<i → i<F → Hgt i 0=Hgt (parent i) (left i) ∧ Hgt i 1=Hgt (parent i) (right i))
    (hh0 : sq (hingeVec Lay 0)≠0)
    (hR : ∀ i, i<F → RatioEqs (z i) (η i) (hingeVec Lay i) (Hgt i 0) (Hgt i 1) (Hgt i 2)) :
    FieldStrain F Lay Hgt (kappaRoot Lay Hgt) (tfield F parent left right Lay z η) := by
  intro i hi k l
  have hsc := hinge_condition F parent left right Lay z η Hgt hp htL hzL hw hHg hh0 hR i hi
  have hfe := face_edge (z i) (η i) (hingeVec Lay i) (Sf F parent left right z η i) (kappaRoot Lay Hgt)
    (Hgt i) hsc (hR i hi) k l
  rw [edge_ratio (Lay i) (z i) (hzL i hi) k l, tfield_sub F parent left right Lay z η i k l]
  have hid := strain_identity (edgeFactor (z i) k l) (hingeVec Lay i) (Sf F parent left right z η i) (η i)
    (ind l-ind k) (kappaRoot Lay Hgt)
  rw [← hfe, ← hid]
  rfl

/-- **The dilated explicit field is a first-order field of the tree (FHT §4.1).** -/
theorem tfield_firstOrder (hp : ∀ i, 0<i → parent i<i)
    (htL : TreeGlued F parent left right Lay) (hzL : ∀ i, i<F → HasRatio (Lay i) (z i))
    (hw : ∀ i, 0<i → i<F → sq (wf parent left right z i)≠0)
    (hHg : ∀ i, 0<i → i<F → Hgt i 0=Hgt (parent i) (left i) ∧ Hgt i 1=Hgt (parent i) (right i))
    (hh0 : sq (hingeVec Lay 0)≠0)
    (hR : ∀ i, i<F → RatioEqs (z i) (η i) (hingeVec Lay i) (Hgt i 0) (Hgt i 1) (Hgt i 2)) :
    FirstOrderField F parent left right Lay Hgt
      (dilate (kappaRoot Lay Hgt) Lay (tfield F parent left right Lay z η)) :=
  dilate_firstOrder F parent left right Lay Hgt _ _ htL
    (tfield_glued F parent left right Lay z η hp htL hzL hw)
    (tfield_strain F parent left right Lay z η Hgt hp htL hzL hw hHg hh0 hR)

end Tree

end ConvexUnfolding.SectionI.TheoremT
