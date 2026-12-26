module

public import ConvexUnfolding.Nets.Labels.ReferenceRecords
public import ConvexUnfolding.Nets.TheoremT.ReferenceDevelopment

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A linear radius bound for the reference development
Actual labelled footprint edges have norm at most 8. Their developed copies
have norm at most 16, and a centered tree has radius at most 16 times its face
count. This supplies the radius premise of body7.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionB.FiniteSchedule
  ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI

/-- Every labelled reference edge remains in the fixed footprint box. -/
theorem recordPoint_edge_bound (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference Ext.coeffHeight x=some o) (mask : Interface.W) (i : Nat) (k l : Fin 3) :
    n1 (sub (Labels.recordPoint x o mask i k) (Labels.recordPoint x o mask i l))≤8 := by
  have a := refPoint_box Ext.coeffHeight x src hx o hr (Labels.recordLabel x mask i k)
  have b := refPoint_box Ext.coeffHeight x src hx o hr (Labels.recordLabel x mask i l)
  have ex := abs_diff_le _ _ _ b.1 a.1
  have ey := abs_diff_le _ _ _ b.2.1 a.2.1
  unfold Labels.recordPoint n1 sub
  change _≤8
  grind

theorem point_norm_from_origin (q : Triangle Rat) (k : Fin 3) :
    n1 (corner q k)≤n1 q.a+n1 (sub (corner q k) q.a) := by
  have h := n1_add_le q.a (sub (corner q k) q.a)
  have he : add q.a (sub (corner q k) q.a)=corner q k := by
    unfold add sub
    apply Prod.ext <;> simp only <;> grind
  rwa [he] at h

/-- The radius accumulates additively along a parent-before-child tree. -/
theorem tree_radius16 (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (Lay : Nat → Triangle Rat) (ht : TreeGlued F parent left right Lay) (h0 : (Lay 0).a=(0,0))
    (he : ∀ i, i<F → ∀ k : Fin 3, n1 (sub (corner (Lay i) k) (Lay i).a)≤16) :
    ∀ i, i<F → ∀ k : Fin 3, n1 (corner (Lay i) k)≤16*(F:Rat) := by
  have ha : ∀ i, i<F → n1 (Lay i).a≤16*(i:Rat) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_cases hz : i=0
      · subst i
        rw [h0,n1_zero]
        simp
      · obtain ⟨hp,ha,hb⟩ := ht i (by omega) hi
        have hpF : parent i<F := by omega
        have hpar := ih (parent i) hp hpF
        have hh := point_norm_from_origin (Lay (parent i)) (left i)
        have he' := he (parent i) hpF (left i)
        have hc : ((parent i:Nat):Rat)+1≤(i:Rat) := by
          have hm := Rat.natCast_le_natCast.mpr (show parent i+1≤i by omega)
          rw [Rat.natCast_add] at hm
          exact hm
        rw [ha]
        grind
  intro i hi k
  have hh := point_norm_from_origin (Lay i) k
  have he' := he i hi k
  have ha' := ha i hi
  have hc : (i:Rat)+1≤(F:Rat) := by
    have hm := Rat.natCast_le_natCast.mpr (show i+1≤F by omega)
    rw [Rat.natCast_add] at hm
    exact hm
  grind

/-- A metric reference development has the exact radius required by body7. -/
theorem record_reference_radius (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference Ext.coeffHeight x=some o) (mask : Interface.W)
    (Lay : Nat → Triangle Rat)
    (ht : TreeGlued (Labels.recordInput x mask).length
      (DeterministicTreeChecker.parent (Labels.recordInput x mask))
      (DeterministicTreeChecker.left (Labels.recordInput x mask))
      (DeterministicTreeChecker.right (Labels.recordInput x mask)) Lay)
    (h0 : (Lay 0).a=(0,0))
    (hm : ∀ i, i<(Labels.recordInput x mask).length → ∀ k l : Fin 3,
      sq (sub (corner (Lay i) k) (corner (Lay i) l))=
        sq (sub (Labels.recordPoint x o mask i k) (Labels.recordPoint x o mask i l)))
    (hc : (Labels.recordInput x mask).length≤1798+2*Interface.srcN x) :
    ∀ i, i<(Labels.recordInput x mask).length →
      n1 (Lay i).a≤16*power (bitLength (1799+2*(schedP Ext.coeffHeight x o).N)) ∧
      n1 (Lay i).b≤16*power (bitLength (1799+2*(schedP Ext.coeffHeight x o).N)) ∧
      n1 (Lay i).c≤16*power (bitLength (1799+2*(schedP Ext.coeffHeight x o).N)) := by
  have he : ∀ i, i<(Labels.recordInput x mask).length → ∀ k : Fin 3,
      n1 (sub (corner (Lay i) k) (Lay i).a)≤16 := by
    intro i hi k
    exact n1_le_16_of_sq _ _ (hm i hi k 0) (recordPoint_edge_bound x src hx o hr mask i k 0)
  have hb := tree_radius16 _ _ _ _ Lay ht h0 he
  have hf : (Labels.recordInput x mask).length < 2^bitLength (1799+2*(schedP Ext.coeffHeight x o).N) := by
    have hp := Fib.HSchedule.lt_two_pow_bitLength (1799+2*(schedP Ext.coeffHeight x o).N)
    have hn : (schedP Ext.coeffHeight x o).N=Interface.srcN x := rfl
    rw [hn] at hp ⊢
    omega
  have hfc := natCast_le_power _ _ hf
  intro i hi
  have ha := hb i hi 0
  have hbb := hb i hi 1
  have hcc := hb i hi 2
  change n1 (Lay i).a≤_ at ha
  change n1 (Lay i).b≤_ at hbb
  change n1 (Lay i).c≤_ at hcc
  exact ⟨by grind,by grind,by grind⟩

#print axioms record_reference_radius
end ConvexUnfolding.SectionJ.TheoremT
