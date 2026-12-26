module

public import ConvexUnfolding.Nets.Canonical.WCoordinateAxis
public import ConvexUnfolding.Nets.Canonical.WEdgeCertificate
public import ConvexUnfolding.Nets.Canonical.WTwoSidedContact

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Carried planar axes in the physical W frame

Every translated barycentric test uses the same vector on its owner face.
For a strictly separated pair, its nine tests consequently certify both
ordered contacts. At a common reference corner its derivative involves
only the difference of the two field values.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.AffineNormalization
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.SectionI.PropW.BindData ConvexUnfolding.SectionI.Strong.ClosedContact

noncomputable section

theorem w_shift_value (Y : Nat → Triangle Rat) (a b : Nat) (i j : Fin 3) (w : Rat × Rat × Rat) :
    Dval Y a b (wVertexWeight i) (wShiftWeight i w) (wVertexWeight j)=
      side (carry (Y a) w) (corner (Y a) i) (corner (Y b) j) := by
  unfold Dval side
  rw [w_carry_shift,w_carry_vertex,w_carry_vertex]

theorem w_shift_derivative (L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (a b : Nat) (i j : Fin 3) (w : Rat × Rat × Rat) (he : corner (L b) j=corner (L a) i) :
    D1val L U a b (wVertexWeight i) (wShiftWeight i w) (wVertexWeight j)=
      det (carry (L a) w) (sub (U b j) (U a i)) := by
  unfold D1val
  simp only [w_carry_shift]
  simp only [w_carry_vertex,he]
  have h (f : Nat) (k : Fin 3) : corner (cornerTri U f) k=U f k := by
    rcases MaskPermutation.fin3_cases k with rfl|rfl|rfl <;> rfl
  rw [h,h]
  unfold det sub
  grind

theorem w_shift_cort (n : Nat) (X L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat) (C Γ : Rat)
    (hc : CorTF n X L U (AdmW 4) C Γ) (a b : Nat) (ha : a<n) (hb : b<n)
    (i j : Fin 3) (w : Rat × Rat × Rat) (hm : AdmW 4 (wShiftWeight i w)) :
    C<side (carry (L a) w) (corner (L a) i) (corner (L b) j) ∨
      (corner (L b) j=corner (L a) i ∧ Γ<det (carry (L a) w) (sub (U b j) (U a i))) →
        0<side (carry (X a) w) (corner (X a) i) (corner (X b) j) := by
  rw [← w_shift_value X]
  rintro (hg|⟨he,hg⟩)
  · apply hc.1 a b _ _ _ ha hb (w_vertex_admissible i) hm (w_vertex_admissible j)
    rwa [w_shift_value]
  · apply hc.2 a b _ _ _ ha hb (w_vertex_admissible i) hm (w_vertex_admissible j)
    · rw [w_shift_value,he]
      unfold side det sub
      grind
    · rwa [w_shift_derivative _ _ _ _ _ _ _ he]

theorem w_strict_both (s t : Triangle Rat) (M N : Fin 3 → Bool) (E : Point Rat)
    (h : ∀ i j, 0<side E (corner s i) (corner t j)) : ContactGlued s t M ∧ ContactGlued t s N := by
  apply w_two_sided_contact E s t M N (fun _ _ => False) (fun _ _ e => False.elim e) (fun i j => Rat.le_of_lt (h i j))
  exact Or.inl (fun i j e => False.elim ((Rat.ne_of_gt (h i j)) e))

private theorem w_carry_dilate (D : Rat) (t : Triangle Rat) (w : Rat × Rat × Rat) :
    carry (mapTriangle (smul D) t) w=smul D (carry t w) := by
  unfold carry combination mapTriangle smul
  apply Prod.ext <;> simp only [] <;> grind

theorem w_layout_raw_triangle (fc : Nat → Tri3) (g : Nat) :
    wRawTriangle fc g=mapTriangle (smul (denB:Rat)) (wPhysicalTriangle fc g) := by
  have h0 := w_raw_corner fc g 0
  have h1 := w_raw_corner fc g 1
  have h2 := w_raw_corner fc g 2
  change Triangle.mk (cpt fc g (0:Fin 3).val) (cpt fc g (1:Fin 3).val) (cpt fc g (2:Fin 3).val)=_
  rw [h0,h1,h2] <;> rfl

theorem w_physical_carry (fc : Nat → Tri3) (g : Nat) (w : Rat × Rat × Rat) (q : Point Rat) (τ : Rat)
    (h : carry (wRawTriangle fc g) w=smul τ q) :
    carry (wPhysicalTriangle fc g) w=smul (τ/(denB:Rat)) q := by
  rw [w_layout_raw_triangle,w_carry_dilate] at h
  have hd : (denB:Rat)≠0 := by decide +kernel
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  apply Prod.ext <;> simp only [smul] at hx hy ⊢ <;> grind

theorem w_carried_int_area (fc : Nat → Tri3) (a b : Nat) (i j : Fin 3) (q : IPt) (τ : Rat) :
    (τ/(denB:Rat)/(denB:Rat))*(isd q (pt (cid fc a i.val)) (pt (cid fc b j.val)) : Rat)=
      side (smul (τ/(denB:Rat)) (toQ q)) (corner (wPhysicalTriangle fc a) i) (corner (wPhysicalTriangle fc b) j) := by
  rw [w_phys_corner,w_phys_corner,w_phys_scale,w_phys_scale]
  simp only [side,smul,det,sub,isd,cpt,cid,toQ,Rat.intCast_sub,Rat.intCast_mul,Rat.div_def,Rat.one_mul]
  grind

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_shift_cort
#print axioms ConvexUnfolding.SectionJ.Canonical.w_carried_int_area
