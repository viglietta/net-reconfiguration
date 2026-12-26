module

public import ConvexUnfolding.Nets.Obstruction.VertexPairs

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Strict vertex contact for a fan of three faces at a trihedral vertex

The first and last copies of the cut ray have equal length. Coincidence
would give a planar realization of all six edges of the spatial tetrahedron.
Its Gram determinant is the nonzero squared triple product. The other ray
pairs are separated directly by a retained hinge.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TrihedralFan

open ConvexUnfolding.SectionI.Strong

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.RationalArea

private def gram3 (a b c u v w : Rat) : Rat :=
  a*b*c+2*u*v*w-a*w*w-b*v*v-c*u*u

private theorem spatial_gram (u v w : Q3) :
    gram3 (sq3 u) (sq3 v) (sq3 w) (dot3 u v) (dot3 u w) (dot3 v w) =
      dot3 (cross3 u v) w * dot3 (cross3 u v) w := by
  unfold gram3 sq3 dot3 cross3
  grind

private theorem planar_gram (u v w : Point Rat) :
    gram3 (sq u) (sq v) (sq w) (dot u v) (dot u w) (dot v w) = 0 := by
  unfold gram3 sq dot
  grind

private theorem developed_gram (o a b : Point Rat) (O A B : Q3)
    (h : Develops (⟨o,a,b⟩ : Triangle Rat) ⟨O,A,B⟩) :
    sq (sub a o)=sq3 (sub3 A O) ∧ dot (sub a o) (sub b o)=dot3 (sub3 A O) (sub3 B O) ∧
      sq (sub b o)=sq3 (sub3 B O) := by
  simpa only [Realizes,spatialData,sideU,sideV,embed_self] using
    develops_realizes _ _ 0 h

/-- Three noncoplanar spatial triangles around a degree-three apex cannot
close the cut into one copy of its other endpoint in a planar unfolding. -/
theorem trihedral_cut_distinct (o a b c d : Point Rat) (O A B C : Q3)
    (h1 : Develops (⟨o,a,b⟩ : Triangle Rat) ⟨O,A,B⟩)
    (h2 : Develops (⟨o,b,c⟩ : Triangle Rat) ⟨O,B,C⟩)
    (h3 : Develops (⟨o,c,d⟩ : Triangle Rat) ⟨O,C,A⟩)
    (hvol : dot3 (cross3 (sub3 A O) (sub3 B O)) (sub3 C O)≠0) : a≠d := by
  intro he
  subst d
  obtain ⟨ha,hu,hb⟩ := developed_gram _ _ _ _ _ _ h1
  obtain ⟨_,hw,hc⟩ := developed_gram _ _ _ _ _ _ h2
  obtain ⟨_,hv,_⟩ := developed_gram _ _ _ _ _ _ h3
  have hvs : dot (sub a o) (sub c o)=dot3 (sub3 A O) (sub3 C O) := by
    unfold dot dot3 at hv ⊢
    grind
  have h := planar_gram (sub a o) (sub b o) (sub c o)
  rw [ha,hb,hc,hu,hvs,hw,spatial_gram] at h
  exact hvol ((Rat.mul_eq_zero.mp h).elim id id)

private theorem planar_sq_nonneg (x : Point Rat) : 0≤sq x := by
  unfold sq dot
  exact Rat.add_nonneg (rational_square_nonneg _) (rational_square_nonneg _)

private theorem compare_opposite (o b a c : Point Rat) (hop : Opposite o b a c) :
    VertexRays.RaysApart o a c := by
  change orient o a c≠0 ∨ dot (sub a o) (sub c o)≤0
  by_cases h : orient o a c=0
  · right
    apply Classical.byContradiction
    intro hneg
    have hdot : 0 < dot (sub a o) (sub c o) := by grind
    have sqn : 0 ≤ sq (sub a o) := planar_sq_nonneg _
    have hid : sq (sub a o)*orient o b c = dot (sub a o) (sub c o)*orient o b a := by
      have e : sq (sub a o)*orient o b c = dot (sub a o) (sub c o)*orient o b a +
          orient o a c*dot (sub b o) (sub a o) := by
        unfold sq dot sub orient
        grind
      rw [h] at e
      grind
    rcases hop with ⟨h1,h2⟩|⟨h1,h2⟩
    · have := Rat.mul_pos hdot h1
      have := Rat.mul_nonneg sqn (show 0 ≤ -orient o b c by grind)
      grind
    · have := Rat.mul_nonneg sqn (Rat.le_of_lt h2)
      have := Rat.mul_pos hdot (show 0 < -orient o b a by grind)
      grind
  · exact Or.inl h

private theorem equal_length_rays (o a d : Point Rat) (hs : sq (sub a o)=sq (sub d o))
    (hne : a≠d) : VertexRays.RaysApart o a d := by
  change orient o a d≠0 ∨ dot (sub a o) (sub d o)≤0
  by_cases h : orient o a d=0
  · right
    apply Classical.byContradiction
    intro hneg
    have hp : 0<dot (sub a o) (sub d o) := by grind
    have hgram := lagrange (sub a o) (sub d o)
    change det (sub a o) (sub d o)=0 at h
    rw [h,←hs] at hgram
    have hs0 := planar_sq_nonneg (sub a o)
    have he : dot (sub a o) (sub d o)=sq (sub a o) := by
      have hprod : (dot (sub a o) (sub d o)-sq (sub a o))*
          (dot (sub a o) (sub d o)+sq (sub a o))=0 := by grind
      have hh := (Rat.mul_eq_zero.mp hprod).resolve_right (by grind)
      grind
    have hz : sq (sub a d)=0 := by unfold sq sub dot at he hs ⊢; grind
    exact hne ((AffineNormalization.sub_zero_iff _ _).mp ((sq_zero_iff _).mp hz))
  · exact Or.inl h

/-- All four outgoing-ray tests at a trihedral fan, from its three actual
spatial metrics and two retained opposite-side decisions. -/
theorem trihedral_fan_rays (o a b c d : Point Rat) (O A B C : Q3)
    (h1 : Develops (⟨o,a,b⟩ : Triangle Rat) ⟨O,A,B⟩)
    (h2 : Develops (⟨o,b,c⟩ : Triangle Rat) ⟨O,B,C⟩)
    (h3 : Develops (⟨o,c,d⟩ : Triangle Rat) ⟨O,C,A⟩)
    (hvol : dot3 (cross3 (sub3 A O) (sub3 B O)) (sub3 C O)≠0)
    (hop : Opposite o b a c) (hop' : Opposite o c b d) :
    VertexRays.RaysApart o a c ∧ VertexRays.RaysApart o a d ∧
      VertexRays.RaysApart o b c ∧ VertexRays.RaysApart o b d := by
  have hd := trihedral_cut_distinct o a b c d O A B C h1 h2 h3 hvol
  have hs := (developed_gram _ _ _ _ _ _ h1).1.trans (developed_gram _ _ _ _ _ _ h3).2.2.symm
  refine ⟨compare_opposite o b a c hop,equal_length_rays o a d hs hd,Or.inl ?_,compare_opposite o c b d hop'⟩
  rcases hop with ⟨_,h⟩|⟨_,h⟩ <;> grind

private theorem spatial_gap (a b c : Point Rat) (v : Rat) (hab : 0<det a b) (hbc : 0<det b c)
    (hG : 0<gram3 (sq a) (sq b) (sq c) (dot a b) v (dot b c)) :
    dot a c < v := by
  let q := sq b*dot a c-dot a b*dot b c
  let t := sq b*v-dot a b*dot b c
  have hq : q = -(det a b*det b c) := by unfold q sq dot det; grind
  have hqneg : q<0 := by rw [hq]; have := Rat.mul_pos hab hbc; grind
  have hb : 0<sq b := by
    have hnn := planar_sq_nonneg b
    by_cases hz : sq b=0
    · rw [(sq_zero_iff _).mp hz] at hab
      unfold det zero at hab
      grind
    · grind
  have hpos := Rat.mul_pos hb hG
  have hzero := planar_gram a b c
  have eqn : q*q-t*t = sq b * (gram3 (sq a) (sq b) (sq c) (dot a b) v (dot b c) -
      gram3 (sq a) (sq b) (sq c) (dot a b) (dot a c) (dot b c)) := by
    unfold q t gram3
    grind
  rw [hzero] at eqn
  have ht : q<t := by
    apply Classical.byContradiction
    intro hle
    have hz := Rat.mul_nonneg (show 0≤q-t by grind) (show 0≤ -t-q by grind)
    grind
  apply Classical.byContradiction
  intro hle
  have hz := Rat.mul_nonneg (Rat.le_of_lt hb) (show 0≤dot a c-v by grind)
  unfold q t at ht
  grind

/-- The strict hinge inequality for any angular cross-section. After unfolding
two noncoplanar faces to opposite sides, the dot product of the two free
rays is smaller than its spatial value. -/
theorem hinge_dot_gap (o a b c : Point Rat) (O A B C : Q3)
    (h1 : Develops (⟨o,a,b⟩ : Triangle Rat) ⟨O,A,B⟩)
    (h2 : Develops (⟨o,b,c⟩ : Triangle Rat) ⟨O,B,C⟩)
    (hvol : dot3 (cross3 (sub3 A O) (sub3 B O)) (sub3 C O)≠0)
    (hAB : 0<orient o a b) (hBC : 0<orient o b c) :
    dot (sub a o) (sub c o)<dot3 (sub3 A O) (sub3 C O) := by
  obtain ⟨ha,hu,hb⟩ := developed_gram _ _ _ _ _ _ h1
  obtain ⟨_,hw,hc⟩ := developed_gram _ _ _ _ _ _ h2
  apply spatial_gap (sub a o) (sub b o) (sub c o) _ hAB hBC
  rw [ha,hb,hc,hu,hw,spatial_gram]
  have hs := rational_square_nonneg (dot3 (cross3 (sub3 A O) (sub3 B O)) (sub3 C O))
  have hz : dot3 (cross3 (sub3 A O) (sub3 B O)) (sub3 C O) *
      dot3 (cross3 (sub3 A O) (sub3 B O)) (sub3 C O) ≠ 0 :=
    fun he => hvol ((Rat.mul_eq_zero.mp he).elim id id)
  grind

/-- Opening a genuine hinge strictly lengthens the chord between its
free tips. These tips can in particular be chosen along two rays by
a cross-section of the vertex cone. -/
theorem opening_chord_strict (o a b c : Point Rat) (O A B C : Q3)
    (h1 : Develops (⟨o,a,b⟩ : Triangle Rat) ⟨O,A,B⟩)
    (h2 : Develops (⟨o,b,c⟩ : Triangle Rat) ⟨O,B,C⟩)
    (hvol : dot3 (cross3 (sub3 A O) (sub3 B O)) (sub3 C O)≠0)
    (hop : Opposite o b a c) : sq3 (sub3 A C) < sq (sub a c) := by
  have ha := (developed_gram _ _ _ _ _ _ h1).1
  have hc := (developed_gram _ _ _ _ _ _ h2).2.2
  have hs := triangle_third_sq (⟨o,a,c⟩ : Triangle Rat)
  have hh : sq3 (sub3 A C)=sq3 (sub3 A O)+sq3 (sub3 C O)-2*dot3 (sub3 A O) (sub3 C O) := by
    unfold sq3 dot3 sub3
    grind
  dsimp only at hs
  have e (x y : Point Rat) : orient o x y = -orient o y x := by unfold orient; grind
  rcases hop with ⟨hp,hn⟩|⟨hn,hp⟩
  · have vr : dot3 (cross3 (sub3 C O) (sub3 B O)) (sub3 A O)= -dot3 (cross3 (sub3 A O) (sub3 B O)) (sub3 C O) := by
      unfold dot3 cross3
      grind
    have gap := hinge_dot_gap o c b a O C B A
      (MaskPermutation.develops_permute .acb _ _ h2) (MaskPermutation.develops_permute .acb _ _ h1)
      (by rw [vr]; grind) (by rw [e c b]; grind) hp
    have ec : dot (sub c o) (sub a o)=dot (sub a o) (sub c o) := by unfold dot; grind
    have es : dot3 (sub3 C O) (sub3 A O)=dot3 (sub3 A O) (sub3 C O) := by unfold dot3; grind
    rw [ec,es] at gap
    grind
  · have gap := hinge_dot_gap o a b c O A B C h1 h2 hvol (by rw [e a b]; grind) hp
    grind

private theorem final_sector (a c d : Point Rat) (hs : sq a=sq d) (hcd : 0<det c d)
    (hca : 0<det c a) (hdot : dot a c<dot d c) : det a d≤0 := by
  apply Classical.byContradiction
  intro hneg
  have hpr : 0<det a d := by grind
  have hnorm : 0≤sq a-dot a d := by
    have h := planar_sq_nonneg (sub a d)
    unfold sq dot at h hs ⊢
    unfold sub at h
    grind
  have eqn : det a d*(dot a c-dot d c)=(sq a-dot a d)*(det c a+det c d) := by
    have e : det a d*(dot a c-dot d c)-(sq a-dot a d)*(det c a+det c d)=(sq d-sq a)*det c a := by
      unfold sq dot det
      grind
    rw [hs] at e
    grind
  have h := Rat.mul_nonneg hnorm (show 0≤det c a+det c d by grind)
  have k := Rat.mul_pos hpr (show 0<dot d c-dot a c by grind)
  grind

/-- A counterclockwise trihedral fan has disjoint first and third interiors
without a full-tree disjointness assumption. -/
theorem trihedral_ccw_disjoint (o a b c d : Point Rat) (O A B C : Q3)
    (h1 : Develops (⟨o,a,b⟩ : Triangle Rat) ⟨O,A,B⟩)
    (h2 : Develops (⟨o,b,c⟩ : Triangle Rat) ⟨O,B,C⟩)
    (h3 : Develops (⟨o,c,d⟩ : Triangle Rat) ⟨O,C,A⟩)
    (hvol : dot3 (cross3 (sub3 A O) (sub3 B O)) (sub3 C O)≠0)
    (hAB : 0<orient o a b) (hBC : 0<orient o b c) (hCD : 0<orient o c d) :
    InteriorsDisjoint (⟨o,a,b⟩ : Triangle Rat) ⟨o,c,d⟩ := by
  obtain ⟨ha,hu,hb⟩ := developed_gram _ _ _ _ _ _ h1
  obtain ⟨_,hw,hc⟩ := developed_gram _ _ _ _ _ _ h2
  obtain ⟨_,hv,hd⟩ := developed_gram _ _ _ _ _ _ h3
  have hvs : dot (sub d o) (sub c o)=dot3 (sub3 A O) (sub3 C O) := by
    unfold dot dot3 at hv ⊢
    grind
  have hgap := hinge_dot_gap o a b c O A B C h1 h2 hvol hAB hBC
  rw [←hvs] at hgap
  have e (x y : Point Rat) : orient o x y = -orient o y x := by unfold orient; grind
  have ea (x : Point Rat) : orient o x o=0 := by unfold orient; grind
  intro z ⟨hs,ht⟩
  by_cases hAC : 0≤orient o a c
  · have hw := closed_in_exterior o c (⟨o,a,b⟩ : Triangle Rat) z
      ⟨by rw [ea]; exact Rat.le_refl,by rw [e c a]; grind,by rw [e c b]; grind⟩ (interior_closed _ _ hs)
    have hp := ((interior_iff_strictEdges (⟨o,c,d⟩ : Triangle Rat) z hCD).mp ht).1
    change 0<orient o c z at hp
    grind
  · have hca : 0<orient o c a := by rw [e c a]; grind
    have hd0 := final_sector (sub a o) (sub c o) (sub d o) (ha.trans hd.symm) hCD hca hgap
    have hw := closed_in_exterior o a (⟨o,c,d⟩ : Triangle Rat) z
      ⟨by rw [ea]; exact Rat.le_refl,by grind,hd0⟩ (interior_closed _ _ ht)
    have hp := ((interior_iff_strictEdges (⟨o,a,b⟩ : Triangle Rat) z hAB).mp hs).1
    change 0<orient o a z at hp
    grind


/-- Any marked apex is the only possible shared point of the terminal
triangles of a trihedral fan. This also proves their interior disjointness
directly in either orientation of the unfolding. -/
theorem trihedral_disjoint_and_contact (o a b c d : Point Rat) (O A B C : Q3)
    (h1 : Develops (⟨o,a,b⟩ : Triangle Rat) ⟨O,A,B⟩)
    (h2 : Develops (⟨o,b,c⟩ : Triangle Rat) ⟨O,B,C⟩)
    (h3 : Develops (⟨o,c,d⟩ : Triangle Rat) ⟨O,C,A⟩)
    (hvol : dot3 (cross3 (sub3 A O) (sub3 B O)) (sub3 C O)≠0)
    (hop : Opposite o b a c) (hop' : Opposite o c b d)
    (mark : Fin 3 → Bool) (hm : mark 0=true) :
    InteriorsDisjoint (⟨o,a,b⟩ : Triangle Rat) ⟨o,c,d⟩ ∧
    ClosedContact.ContactGlued (⟨o,a,b⟩ : Triangle Rat) ⟨o,c,d⟩ mark := by
  have e (x y : Point Rat) : orient o x y = -orient o y x := by unfold orient; grind
  have hbc := e b c
  have hab := e a b
  have hcd := e c d
  have hsign : (0<orient o a b ∧ 0<orient o b c ∧ 0<orient o c d) ∨
      (0<orient o d c ∧ 0<orient o c b ∧ 0<orient o b a) := by
    rcases hop with _|_ <;> rcases hop' with _|_ <;> grind
  have hdis : InteriorsDisjoint (⟨o,a,b⟩ : Triangle Rat) ⟨o,c,d⟩ := by
    rcases hsign with ⟨ha,hb,hc⟩|⟨hc,hb,ha⟩
    · exact trihedral_ccw_disjoint o a b c d O A B C h1 h2 h3 hvol ha hb hc
    · have hva : dot3 (cross3 (sub3 A O) (sub3 C O)) (sub3 B O) =
          -dot3 (cross3 (sub3 A O) (sub3 B O)) (sub3 C O) := by
        unfold dot3 cross3
        grind
      have hr := trihedral_ccw_disjoint o d c b a O A C B
        (MaskPermutation.develops_permute .acb _ _ h3) (MaskPermutation.develops_permute .acb _ _ h2)
        (MaskPermutation.develops_permute .acb _ _ h1) (by rw [hva]; grind) hc hb ha
      have hs := (MaskPermutation.disjoint_permute .acb .acb
        (⟨o,c,d⟩ : Triangle Rat) (⟨o,a,b⟩ : Triangle Rat)).mp hr
      exact fun z ⟨hu,hv⟩ => hs z ⟨hv,hu⟩
  refine ⟨hdis, VertexRays.markedCorner_contact (⟨o,a,b⟩ : Triangle Rat) ⟨o,c,d⟩ mark 0 0 hm rfl ?_ ?_ hdis ?_⟩
  · change orient o a b ≠ 0
    rcases hsign with _|_ <;> grind
  · change orient o c d ≠ 0
    rcases hsign with _|_ <;> grind
  · obtain ⟨hac,had,hbc',hbd⟩ := trihedral_fan_rays o a b c d O A B C h1 h2 h3 hvol hop hop'
    intro u v hu hv
    rcases MaskPermutation.fin3_cases u with rfl|rfl|rfl <;>
      rcases MaskPermutation.fin3_cases v with rfl|rfl|rfl <;>
      first | exact False.elim (hu rfl) | exact False.elim (hv rfl) | exact hac | exact had | exact hbc' | exact hbd

end ConvexUnfolding.SectionJ.TrihedralFan

#print axioms ConvexUnfolding.SectionJ.TrihedralFan.trihedral_fan_rays

#print axioms ConvexUnfolding.SectionJ.TrihedralFan.trihedral_ccw_disjoint

#print axioms ConvexUnfolding.SectionJ.TrihedralFan.trihedral_disjoint_and_contact

#print axioms ConvexUnfolding.SectionJ.TrihedralFan.opening_chord_strict
