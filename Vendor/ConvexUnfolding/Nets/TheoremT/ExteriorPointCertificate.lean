module

public import ConvexUnfolding.Nets.TheoremT.ExteriorEdgeCertificate
public import ConvexUnfolding.Nets.TheoremT.ExteriorIncidentAxis
public import ConvexUnfolding.Nets.TheoremT.ExteriorPointSegments
public import ConvexUnfolding.Nets.TheoremT.ExteriorTightRejection

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Quantitative unit-weight certificates on incident supporting edges
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib.FwdK
open ConvexUnfolding.SectionI.Fib.H2W ConvexUnfolding.SectionI.Fib.FwdB

theorem unit_corner_mem (q : Triangle Rat) (k : Fin 3) : corner q k∈corners3 q := by
  rw [←unitAt_carry]
  exact carry_mem _ _ (unitAt_mem k)

theorem unit_edge_positive (q : Nat → Triangle Rat) (V : Nat → Fin 3 → Q2) (f g : Nat) (ds dr : Rat)
    (S : Q2 → Prop) (hgap : TripleReserve S ds) (Adm : Wt → Prop) (ha : ∀ w∈U3, Adm w)
    (hfS : ∀ u : Fin 3, S (corner (q f) u)) (hgS : ∀ u : Fin 3, S (corner (q g) u))
    (i j k : Fin 3) (p : Q2) (hpf : corner (q f) i=p) (hpg : corner (q g) k=p)
    (sg : Rat) (hsg : sg=1 ∨ sg= -1) (hdir : SupportsDir (q f) (q g) (scale2 sg (sub2 (corner (q f) j) p)))
    (htight : ∀ l : Fin 3, orient p (corner (q f) j) (corner (q g) l)=0 →
      dr≤sg*D1val q V f g (unitAt i) (unitAt j) (unitAt l)) : CertAny q V Adm f g ds dr := by
  refine ⟨unitAt i,unitAt j,sg,bary_U3 _ (unitAt_mem i),bary_U3 _ (unitAt_mem j),
    ha _ (unitAt_mem i),ha _ (unitAt_mem j),hsg,?_,?_⟩
  · intro w hw
    obtain ⟨l,rfl⟩ := unitAt_surj _ hw
    unfold CompOK
    rw [dval_orient,unitAt_carry,unitAt_carry,unitAt_carry,hpf]
    by_cases hz : orient p (corner (q f) j) (corner (q g) l)=0
    · exact Or.inr ⟨hz,htight l hz⟩
    · have hh := hdir _ (unit_corner_mem _ i) _ (unit_corner_mem _ l)
      rw [hpf] at hh
      have hside : 0≤sg*orient p (corner (q f) j) (corner (q g) l) := by
        unfold det2 sub2 scale2 at hh; unfold orient; grind
      apply Or.inl
      rcases hsg with rfl|rfl
      · rw [Rat.one_mul] at hside ⊢
        exact hgap _ _ _ (hpf ▸ hfS i) (hfS j) (hgS l) (by grind)
      · have eq : -1*orient p (corner (q f) j) (corner (q g) l)=orient (corner (q f) j) p (corner (q g) l) := by
          unfold orient; grind
        rw [eq]
        apply hgap _ _ _ (hfS j) (hpf ▸ hfS i) (hgS l)
        grind
  · intro w hw
    obtain ⟨l,rfl⟩ := unitAt_surj _ hw
    rw [dval_orient,unitAt_carry,unitAt_carry,unitAt_carry,hpf]
    have hh := hdir _ (unit_corner_mem _ l) _ (unit_corner_mem _ k)
    rw [hpg] at hh
    unfold det2 scale2 sub2 at hh; unfold orient; grind

theorem paired_derivatives (q : Nat → Triangle Rat) (V : Nat → Fin 3 → Q2)
    (f g : Nat) (i j k l : Fin 3) (hp : corner (q f) i=corner (q g) k) (sg : Rat) :
    sg*D1val q V f g (unitAt i) (unitAt j) (unitAt l)+sg*D1val q V g f (unitAt k) (unitAt l) (unitAt j)=
      sg*D1val q V f g (unitAt i) (unitAt j) (unitAt k)+sg*D1val q V g f (unitAt k) (unitAt l) (unitAt i) := by
  simp only [D1val,unitAt_carry,unitAt_field,hp,det,sub]
  grind

theorem opposing_zero_indices (s : Triangle Rat) (hs : Counterclockwise s) (p a : Q2)
    (hn : a≠p) (k l : Fin 3) (hk : corner s k=p) (hl : orient p a (corner s l)=0)
    (hlk : l≠k) : ∀ u : Fin 3, orient p a (corner s u)=0 → u=k ∨ u=l := by
  intro u hu
  apply zero_edge_corner s hs k l u (Ne.symm hlk)
  rw [hk]
  have hne : sub2 a p≠(0,0) := by
    intro eq
    have ex := congrArg Prod.fst eq
    have ey := congrArg Prod.snd eq
    exact hn (by apply Prod.ext <;> unfold sub2 at ex ey <;> grind)
  obtain ⟨c,hc⟩ := exact_multiple (sub2 a p) (sub2 (corner s l) p) hne hl
  have ex := congrArg Prod.fst hc
  have ey := congrArg Prod.snd hc
  unfold scale2 sub2 at ex ey
  unfold orient at hu ⊢
  grind

theorem positive_signed_scale (a q U : Q2) (w : Rat) (h : 0<w) (he : a=scale2 w q) :
    0<det2 q U → 0<det2 a U := by
  intro hq
  have hpos := Rat.mul_pos h hq
  rw [he]
  unfold det2 scale2 at *; grind

def PositiveMargins (s t : Triangle Rat) (U : Q2) (dr : Rat) : Prop :=
  ∀ d, (FaceVector s d ∨ FaceVector t d) → SupportsDir s t d → 0<det2 d U → dr≤det2 d U

theorem positive_margin_reverse (s t : Triangle Rat) (u v : Q2) (dr : Rat)
    (h : PositiveMargins s t (sub2 v u) dr) : PositiveMargins t s (sub2 u v) dr := by
  intro d hd hh hpos
  have h' : SupportsDir s t (scale2 (-1) d) := by
    intro z hz y hy
    have := hh y hy z hz
    unfold det2 sub2 scale2 at *; grind
  have he : det2 (scale2 (-1) d) (sub2 v u)=det2 d (sub2 u v) := by unfold det2 scale2 sub2; grind
  rw [←he]
  exact h _ (hd.elim (fun h => Or.inr (reverse_vector _ _ h)) (fun h => Or.inl (reverse_vector _ _ h))) h' (he ▸ hpos)

theorem incident_face_vector (t : Triangle Rat) (p a : Q2) (hp : p∈corners3 t) (ha : a∈corners3 t)
    (hn : a≠p) (sg : Rat) (hsg : sg=1 ∨ sg= -1) : FaceVector t (scale2 sg (sub2 a p)) := by
  rcases hsg with rfl|rfl
  · exact ⟨p,hp,a,ha,Ne.symm hn,by apply Prod.ext <;> unfold scale2 sub2 <;> grind⟩
  · exact ⟨a,ha,p,hp,hn,by apply Prod.ext <;> unfold scale2 sub2 <;> grind⟩

#print axioms unit_edge_positive
#print axioms paired_derivatives
end ConvexUnfolding.SectionK.ExteriorSAT
