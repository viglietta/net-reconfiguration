module

public import ConvexUnfolding.Nets.TheoremT.ExteriorOverlapRows
public import ConvexUnfolding.Nets.TheoremT.ExteriorTightAxes

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Strict failure of all twelve candidates from one entering shared corner
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionI.Fib.H2W
open ConvexUnfolding.SectionK.ExteriorOverlap

def FaceVector (q : Triangle Rat) (d : Q2) : Prop :=
  ∃ a∈corners3 q, ∃ b∈corners3 q, a≠b ∧ d=sub2 b a

def TightNegative (s t : Triangle Rat) (U : Q2) (dr : Rat) : Prop :=
  ∀ d, (FaceVector s d ∨ FaceVector t d) → SupportsDir s t d → det2 d U≤ -dr

theorem reverse_vector (q : Triangle Rat) (d : Q2) (h : FaceVector q d) : FaceVector q (scale2 (-1) d) := by
  obtain ⟨a,ha,b,hb,hn,rfl⟩ := h
  exact ⟨b,hb,a,ha,Ne.symm hn,by apply Prod.ext <;> unfold scale2 sub2 <;> grind⟩

theorem reverse_tight (s t : Triangle Rat) (u v : Q2) (dr : Rat)
    (h : TightNegative s t (sub2 v u) dr) : TightNegative t s (sub2 u v) dr := by
  intro d hd hh
  have h' : SupportsDir s t (scale2 (-1) d) := by
    intro z hz y hy
    have := hh y hy z hz
    unfold det2 sub2 scale2 at *; grind
  have hm := h (scale2 (-1) d) (hd.elim (fun ha => Or.inr (reverse_vector t d ha))
    (fun ha => Or.inl (reverse_vector s d ha))) h'
  simp only [det2,scale2,sub2] at hm ⊢; grind

theorem cyc_weights (q : Triangle Rat) (h : Counterclockwise q) (e : Wt × Wt × Wt) (he : e∈edges3) :
    (e.1∈U3 ∧ e.2.1∈U3 ∧ e.2.2∈U3) ∧
    (∀ u∈U3, u=e.1 ∨ u=e.2.1 ∨ u=e.2.2) ∧
    0<orient (carry q e.1) (carry q e.2.1) (carry q e.2.2) := by
  simp only [edges3,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl
  all_goals refine ⟨by simp [U3],?_,?_⟩
  all_goals first | (intro u hu; simp only [U3,List.mem_cons,List.not_mem_nil,or_false] at hu; grind) | skip
  all_goals simp only [carry_e0,carry_e1,carry_e2]; unfold Counterclockwise orient at h; unfold orient; grind

theorem d1_shared_edge (q : Nat → Triangle Rat) (V : Nat → Fin 3 → Q2) (f g : Nat) (a b c z : Wt)
    (hf : z=a ∨ z=b) (hp : carry (q g) c=carry (q f) z) :
    Dval q f g a b c=0 ∧ D1val q V f g a b c=
      det2 (sub2 (carry (q f) b) (carry (q f) a)) (sub2 (carry (cornerTri V g) c) (carry (cornerTri V f) z)) := by
  rcases hf with rfl|rfl <;> constructor <;> simp only [Dval,D1val,hp,det,sub,det2,sub2] <;> grind

theorem d1_shared_parallel (q : Nat → Triangle Rat) (V : Nat → Fin 3 → Q2) (f g : Nat) (a b c z : Wt)
    (hp : carry (q g) c=carry (q f) z) :
    Dval q f g z (parW a b z) c=0 ∧ D1val q V f g z (parW a b z) c=
      det2 (sub2 (carry (q f) b) (carry (q f) a)) (sub2 (carry (cornerTri V g) c) (carry (cornerTri V f) z)) := by
  have he : sub (carry (q f) (parW a b z)) (carry (q f) z)=sub (carry (q f) b) (carry (q f) a) := by
    apply Prod.ext <;> unfold carry parW combination sub <;> grind
  constructor
  · simp only [Dval,hp]; unfold det sub; grind
  · unfold D1val
    rw [hp,he]
    unfold det sub det2 sub2; grind

theorem tight_cand_fail (q : Nat → Triangle Rat) (V : Nat → Fin 3 → Q2) (f g : Nat) (ds dr : Rat)
    (hf : Counterclockwise (q f)) (C : Q2 → Prop) (hgap : PositiveSideReserve C ds)
    (hfC : ∀ z∈U3, C (carry (q f) z)) (hgC : ∀ z∈U3, C (carry (q g) z))
    (a b : Wt) (ha : a∈U3) (hb : b∈U3) (hp : carry (q g) b=carry (q f) a)
    (hneg : TightNegative (q f) (q g) (sub2 (carry (cornerTri V g) b) (carry (cornerTri V f) a)) dr)
    (e : Wt × Wt × Wt) (he : e∈edges3) : CandFail q V f g e ds dr := by
  obtain ⟨⟨hu,hv,hw⟩,hcases,hcc⟩ := cyc_weights (q f) hf e he
  let u := carry (q f) e.1
  let v := carry (q f) e.2.1
  let w := carry (q f) e.2.2
  let dv := sub2 v u
  let U := sub2 (carry (cornerTri V g) b) (carry (cornerTri V f) a)
  have hcc' : 0<orient u v w := hcc
  have hne : u≠v := by intro eq; rw [eq] at hcc'; unfold orient at hcc'; grind
  have hvec : FaceVector (q f) dv := ⟨u,carry_mem _ _ hu,v,carry_mem _ _ hv,hne,rfl⟩
  have heights (z : Q2) (hz : z∈corners3 (q f)) : 0≤orient u v z ∧ orient u v z≤orient u v w := by
    obtain ⟨i,hi,rfl⟩ := weight_of_corner _ _ hz
    exact edge_extremes u v w _ hcc' ((hcases i hi).imp (congrArg _) (fun hh => hh.imp (congrArg _) (congrArg _)))
  constructor
  · by_cases pos : ∃ c∈U3, 0<orient u v (carry (q g) c)
    · obtain ⟨c,hc,h⟩ := pos
      refine ⟨c,hc,Or.inl ?_⟩
      rw [Rat.one_mul,dval_orient]
      exact hgap v u (carry (q g) c) u (hfC _ hv) (hfC _ hu) (hgC _ hc) (hfC _ hu) h
    · have le (y : Q2) (hy : y∈corners3 (q g)) : orient u v y≤0 := by
        obtain ⟨c,hc,rfl⟩ := weight_of_corner _ _ hy
        exact Rat.not_lt.mp (fun h => pos ⟨c,hc,h⟩)
      have hdir : SupportsDir (q f) (q g) (scale2 (-1) dv) := by
        intro z hz y hy
        have h1 := (heights z hz).1
        have h2 := le y hy
        change 0≤det2 (scale2 (-1) (sub2 v u)) (sub2 y z)
        unfold scale2 det2 sub2; unfold orient at h1 h2; grind
      have hn := hneg _ (Or.inl (reverse_vector _ _ hvec)) hdir
      have hh : a=e.1 ∨ a=e.2.1 := by
        have hh := le _ (carry_mem _ _ hb)
        rw [hp] at hh
        rcases hcases a ha with h|h|h
        · exact Or.inl h
        · exact Or.inr h
        · rw [h] at hh
          exact False.elim (Rat.not_le.mpr hcc' hh)
      obtain ⟨hzero,hd⟩ := d1_shared_edge q V f g e.1 e.2.1 b a hh hp
      refine ⟨b,hb,Or.inr ⟨hzero,?_⟩⟩
      rw [hd,Rat.one_mul]
      change dr≤det2 dv U
      change det2 (scale2 (-1) dv) U≤ -dr at hn
      simp only [det2,scale2] at hn ⊢; grind
  · by_cases pos : ∃ c∈U3, orient u v (carry (q g) c)<orient u v w
    · obtain ⟨c,hc,h⟩ := pos
      have hpos : 0<det2 dv (sub2 w (carry (q g) c)) := by dsimp only [dv]; rw [det_difference]; grind
      have hh := hgap v u w (carry (q g) c) (hfC _ hv) (hfC _ hu) (hfC _ hw) (hgC _ hc) hpos
      refine ⟨c,hc,Or.inl ?_⟩
      rw [dval_par]
      change ds≤ -1*(orient u v (carry (q g) c)-orient u v w)
      rw [det_difference] at hh; grind
    · have le (y : Q2) (hy : y∈corners3 (q g)) : orient u v w≤orient u v y := by
        obtain ⟨c,hc,rfl⟩ := weight_of_corner _ _ hy
        exact Rat.not_lt.mp (fun h => pos ⟨c,hc,h⟩)
      have hdir : SupportsDir (q f) (q g) dv := by
        intro z hz y hy
        have h1 := (heights z hz).2
        have h2 := le y hy
        dsimp only [dv]; rw [det_difference]; grind
      have hn := hneg _ (Or.inl hvec) hdir
      have hh : a=e.2.2 := by
        have hh := le _ (carry_mem _ _ hb)
        rw [hp] at hh
        rcases hcases a ha with h|h|h
        · rw [h] at hh; change orient u v w≤orient u v u at hh
          unfold orient at hh hcc'; grind
        · rw [h] at hh; change orient u v w≤orient u v v at hh
          unfold orient at hh hcc'; grind
        · exact h
      subst a
      obtain ⟨hzero,hd⟩ := d1_shared_parallel q V f g e.1 e.2.1 b e.2.2 hp
      refine ⟨b,hb,Or.inr ⟨hzero,?_⟩⟩
      rw [hd]
      grind

theorem all_tight_rejection (q : Nat → Triangle Rat) (V : Nat → Fin 3 → Q2) (f g : Nat) (ds dr : Rat)
    (hf : Counterclockwise (q f)) (hg : Counterclockwise (q g)) (C : Q2 → Prop) (hgap : PositiveSideReserve C ds)
    (hfC : ∀ z∈U3, C (carry (q f) z)) (hgC : ∀ z∈U3, C (carry (q g) z))
    (a b : Wt) (ha : a∈U3) (hb : b∈U3) (hp : carry (q g) b=carry (q f) a)
    (hneg : TightNegative (q f) (q g) (sub2 (carry (cornerTri V g) b) (carry (cornerTri V f) a)) dr) :
    Rejection q V f g ds dr := fun e he =>
  ⟨tight_cand_fail q V f g ds dr hf C hgap hfC hgC a b ha hb hp hneg e he,
   tight_cand_fail q V g f ds dr hg C hgap hgC hfC b a hb ha hp.symm (reverse_tight _ _ _ _ _ hneg) e he⟩

#print axioms all_tight_rejection
end ConvexUnfolding.SectionK.ExteriorSAT
