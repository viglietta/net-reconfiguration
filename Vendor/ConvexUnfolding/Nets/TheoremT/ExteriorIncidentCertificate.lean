module

public import ConvexUnfolding.Nets.TheoremT.ExteriorPointCertificate

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Select a paid carrier when two incident supporting edges point away from one another
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib.FwdK
open ConvexUnfolding.SectionI.Fib.H2W ConvexUnfolding.SectionI.Fib.FwdB

theorem ccw_corner_inj (q : Triangle Rat) (h : Counterclockwise q) (i j : Fin 3)
    (he : corner q i=corner q j) : i=j := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  all_goals first | rfl | skip
  all_goals have hx := congrArg Prod.fst he
  all_goals have hy := congrArg Prod.snd he
  all_goals dsimp [corner] at hx hy
  all_goals unfold Counterclockwise orient at h
  all_goals rw [hx,hy] at h
  all_goals grind

theorem reverse_support (s t : Triangle Rat) (d : Q2) (h : SupportsDir s t d) :
    SupportsDir t s (scale2 (-1) d) := by
  intro a ha b hb
  have := h b hb a ha
  unfold det2 sub2 scale2 at *; grind

theorem positive_scale_support (s t : Triangle Rat) (d : Q2) (c : Rat) (hc : 0<c)
    (h : SupportsDir s t d) : SupportsDir s t (scale2 c d) := by
  intro a ha b hb
  have := Rat.mul_nonneg (Rat.le_of_lt hc) (h a ha b hb)
  unfold det2 scale2 at *; grind

theorem endpoint_paid (q : Nat → Triangle Rat) (V : Nat → Fin 3 → Q2) (f g : Nat)
    (i j k : Fin 3) (p : Q2) (hpf : corner (q f) i=p) (hpg : corner (q g) k=p) (sg : Rat) :
    sg*D1val q V f g (unitAt i) (unitAt j) (unitAt k)=
      det2 (scale2 sg (sub2 (corner (q f) j) p)) (sub2 (V g k) (V f i)) := by
  rw [endpoint_row q V f g i j k i (hpg.trans hpf.symm) (Or.inl rfl),hpf]
  unfold det2 det scale2 sub2 sub; grind

theorem left_incident_cert (q : Nat → Triangle Rat) (V : Nat → Fin 3 → Q2) (f g : Nat)
    (ds dr : Rat) (S : Q2 → Prop) (hgap : TripleReserve S ds) (Adm : Wt → Prop) (ha : ∀ w∈U3, Adm w)
    (hfS : ∀ u : Fin 3, S (corner (q f) u)) (hgS : ∀ u : Fin 3, S (corner (q g) u))
    (hf : Counterclockwise (q f)) (hg : Counterclockwise (q g)) (i j k : Fin 3) (p : Q2)
    (hpf : corner (q f) i=p) (hpg : corner (q g) k=p) (hana : corner (q f) j≠p)
    (sg : Rat) (hsg : sg=1 ∨ sg= -1) (hdir : SupportsDir (q f) (q g) (scale2 sg (sub2 (corner (q f) j) p)))
    (hpos : 0<det2 (scale2 sg (sub2 (corner (q f) j) p)) (sub2 (V g k) (V f i)))
    (honly : OnlyPoint (q f) (q g) p) (hm : PositiveMargins (q f) (q g) (sub2 (V g k) (V f i)) dr) :
    CertAny q V Adm f g ds dr ∨ CertAny q V Adm g f ds dr := by
  let a := corner (q f) j
  have hp : p∈corners3 (q f) ∧ p∈corners3 (q g) := ⟨hpf ▸ unit_corner_mem _ i,hpg ▸ unit_corner_mem _ k⟩
  have hA := hm _ (Or.inl (incident_face_vector (q f) p a hp.1 (unit_corner_mem _ j) hana sg hsg)) hdir hpos
  have hAp : dr≤sg*D1val q V f g (unitAt i) (unitAt j) (unitAt k) := by
    rw [endpoint_paid q V f g i j k p hpf hpg sg]; exact hA
  by_cases extra : ∃l : Fin 3, l≠k ∧ orient p a (corner (q g) l)=0
  · obtain ⟨l,hl,hz⟩ := extra
    let b := corner (q g) l
    have hbnb : b≠p := fun h => hl (ccw_corner_inj _ hg l k (h.trans hpg.symm))
    obtain ⟨c,hc,he⟩ := opposite_incident_rays (q f) (q g) hf hg p a b hp
      (unit_corner_mem _ j) (unit_corner_mem _ l) hana hbnb hz honly
    have he' : scale2 sg (sub2 b p)=scale2 (-1) (scale2 (-c) (scale2 sg (sub2 a p))) := by
      rw [he]; apply Prod.ext <;> unfold scale2 <;> grind
    have hrev : SupportsDir (q g) (q f) (scale2 sg (sub2 b p)) := by
      rw [he']
      exact reverse_support _ _ _ (positive_scale_support _ _ _ _ (by grind : 0< -c) hdir)
    have hposB : 0<det2 (scale2 sg (sub2 b p)) (sub2 (V f i) (V g k)) := by
      have pos := Rat.mul_pos (show 0< -c by grind) hpos
      rw [he']
      change 0<det2 (scale2 (-1) (scale2 (-c) (scale2 sg (sub2 (corner (q f) j) p)))) (sub2 (V f i) (V g k))
      unfold det2 scale2 sub2 at *; grind
    have hB := positive_margin_reverse _ _ _ _ _ hm _
      (Or.inl (incident_face_vector (q g) p b hp.2 (unit_corner_mem _ l) hbnb sg hsg)) hrev hposB
    have hBp : dr≤sg*D1val q V g f (unitAt k) (unitAt l) (unitAt i) := by
      rw [endpoint_paid q V g f k l i p hpg hpf sg]; exact hB
    have hsum := paired_derivatives q V f g i j k l (hpf.trans hpg.symm) sg
    by_cases hAb : dr≤sg*D1val q V f g (unitAt i) (unitAt j) (unitAt l)
    · apply Or.inl
      apply unit_edge_positive q V f g ds dr S hgap Adm ha hfS hgS i j k p hpf hpg sg hsg hdir
      intro u hu
      rcases opposing_zero_indices _ hg p a hana k l hpg hz hl u hu with rfl|rfl
      · exact hAp
      · exact hAb
    · have hBa : dr≤sg*D1val q V g f (unitAt k) (unitAt l) (unitAt j) := by grind
      have hz' : orient p b a=0 := by change orient p a b=0 at hz; unfold orient at *; grind
      have hji : j≠i := fun h => hana (h ▸ hpf)
      apply Or.inr
      apply unit_edge_positive q V g f ds dr S hgap Adm ha hgS hfS k l i p hpg hpf sg hsg hrev
      intro u hu
      rcases opposing_zero_indices _ hf p b hbnb i j hpf hz' hji u hu with rfl|rfl
      · exact hBp
      · exact hBa
  · apply Or.inl
    apply unit_edge_positive q V f g ds dr S hgap Adm ha hfS hgS i j k p hpf hpg sg hsg hdir
    intro u hu
    obtain rfl : u=k := Classical.byContradiction (fun hn => extra ⟨u,hn,hu⟩)
    exact hAp

theorem corner_index_of_mem (t : Triangle Rat) (z : Q2) (hz : z∈corners3 t) :
    ∃k : Fin 3, corner t k=z := by
  simp only [corners3,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

theorem point_positive_cert (q : Nat → Triangle Rat) (V : Nat → Fin 3 → Q2) (f g : Nat)
    (ds dr : Rat) (S : Q2 → Prop) (hgap : TripleReserve S ds) (Adm : Wt → Prop) (ha : ∀ w∈U3, Adm w)
    (hfS : ∀ u : Fin 3, S (corner (q f) u)) (hgS : ∀ u : Fin 3, S (corner (q g) u))
    (hf : Counterclockwise (q f)) (hg : Counterclockwise (q g)) (i k : Fin 3) (p d : Q2)
    (hpf : corner (q f) i=p) (hpg : corner (q g) k=p) (hdir : SupportsDir (q f) (q g) d)
    (hpos : 0<det2 d (sub2 (V g k) (V f i))) (honly : OnlyPoint (q f) (q g) p)
    (hm : PositiveMargins (q f) (q g) (sub2 (V g k) (V f i)) dr) :
    CertAny q V Adm f g ds dr ∨ CertAny q V Adm g f ds dr := by
  have hp : p∈corners3 (q f) ∧ p∈corners3 (q g) := ⟨hpf ▸ unit_corner_mem _ i,hpg ▸ unit_corner_mem _ k⟩
  obtain ⟨z,sg,hz,hn,hsg,hd,ho⟩ := positive_incident_axis _ _ hf p d _ hp hdir hpos
  rcases hz with hz|hz
  · obtain ⟨j,hj⟩ := corner_index_of_mem _ _ hz
    rw [←hj] at hd ho hn
    exact left_incident_cert q V f g ds dr S hgap Adm ha hfS hgS hf hg i j k p hpf hpg hn sg hsg hd ho honly hm
  · obtain ⟨j,hj⟩ := corner_index_of_mem _ _ hz
    have he : scale2 (-sg) (sub2 (corner (q g) j) p)=scale2 (-1) (scale2 sg (sub2 z p)) := by
      rw [hj]; apply Prod.ext <;> unfold scale2 <;> grind
    have hd' : SupportsDir (q g) (q f) (scale2 (-sg) (sub2 (corner (q g) j) p)) := he ▸ reverse_support _ _ _ hd
    have ho' : 0<det2 (scale2 (-sg) (sub2 (corner (q g) j) p)) (sub2 (V f i) (V g k)) := by
      rw [he]; unfold det2 scale2 sub2 at *; grind
    have hsg' : -sg=1 ∨ -sg= -1 := by rcases hsg with rfl|rfl <;> decide
    exact (left_incident_cert q V g f ds dr S hgap Adm ha hgS hfS hg hf k j i p hpg hpf (hj ▸ hn)
      (-sg) hsg' hd' ho' ⟨honly.2,honly.1⟩ (positive_margin_reverse _ _ _ _ _ hm)).symm

#print axioms point_positive_cert
end ConvexUnfolding.SectionK.ExteriorSAT
