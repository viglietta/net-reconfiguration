import Bridge.EmitPortBalance
import Bridge.EmitAssemblySide
import ConvexUnfolding.Nets.TheoremT.ExteriorActualSelector
import ConvexUnfolding.Nets.Tables.NominalFieldFormula

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open SectionI SectionI.Ext SectionI.TheoremT SectionI.Fib.CT SectionI.Fib.Hol
open SectionJ.TheoremT SectionJ.TheoremT.SourcePhase SectionJ.Registered
open SingleCut Chain Chain.Cuts ColumnFaces
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 560000
variable {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q L H C A k f : Nat} {mask : List Bool}
open Fan RationalTreeDevelopment
variable {a : SingleCut.Column.Seats (Sum (Fin n) Bool)}
    {j : SingleCut.Column.Switches (Slots.Item I.problem.cnf)}
    (z : Scene I reg p q H C A k f (hinges I reg a j))

def twist (m : Rat × Q2) (δ : Rat) (b : Bool) : Rat × Q2 :=
  if b then (m.1+δ, sub2 m.2 (scale2 δ (J2 centerPoint))) else m

def clean (U : Nat → Fin 3 → Q2) (m : Rat × Q2) (δ : Rat) (i : Nat) (l : Fin 3) : Q2 :=
  sub2 (U i l) (phaseAt (twist m δ (CanB.bList.contains i)) (corner (ideal i) l))

private theorem cancel (x y u v : Q2) (m : Rat × Q2) :
    dot (sub y x) (sub (sub2 v (phaseAt m y)) (sub2 u (phaseAt m x))) =
      dot (sub y x) (sub v u) := by
  have h := perpendicular x y m
  simp only [dot,sub,sub2] at *
  grind only

theorem clean_strain (fine : Precision I.problem p q L) (m : Rat × Q2) (δ : Rat) :
    FieldStrain 1797 ideal (nominalHeight CanB.footP (height I H) 1 CanB.e0)
      0 (clean z.localSpeed m δ) := by
  intro i hi x y
  unfold clean
  rw [cancel]
  exact z.strain fine (canonical reg a j) _ hi _ _

theorem clean_coherent (m : Rat × Q2) (δ : Rat) :
    SelectedCornerGlued CanB.footP 1 CanB.e0 (clean z.localSpeed m δ) := by
  intro h hm l r eq e
  have same := z.coherent (canonical reg a j) h hm l r eq e
  simp only [← labelAt_HGTcorner] at eq
  have agree : corner (ideal h.1) l = corner (ideal h.2.1) r := on_ideal eq
  unfold clean
  rw [same,same_side h hm,agree]

private theorem compensate (s t : Rat) (u v x y : Q2) (m : Rat × Q2) (δ : Rat)
    (c : Nat) (hc : c < 3) (h : sub2 y (phase s t u v c x) = phaseAt m x) :
    sub2 y (phaseAt (twist m δ (decide (c = 0))) x) =
    phaseAt ((sourcePhases fpPt (s-δ) (s+t) (sub2 u (scale2 δ centerPoint)).1
      (sub2 u (scale2 δ centerPoint)).2 (add2 u v).1 (add2 u v).2).getD c (0,(0,0))) x := by
  unfold phase sweep at h
  rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl
  · rw [phase_zero fpPt s (s+t) u (add2 u v)] at h
    rw [phase_zero fpPt (s-δ) (s+t) (sub2 u (scale2 δ centerPoint)) (add2 u v)]
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply Prod.ext <;> simp only [twist,decide_true,ite_true,phaseAt,sub2,J2,add2,scale2] at * <;>
      grind only
  · rw [phase_one fpPt s (s+t) u (add2 u v)] at h
    rw [phase_one fpPt (s-δ) (s+t) (sub2 u (scale2 δ centerPoint)) (add2 u v)]
    change sub2 y (phaseAt m x) = _
    rw [← h]
    apply Prod.ext <;> simp only [sub2] <;> grind only
  · rw [phase_two fpPt s (s+t) u (add2 u v)] at h
    rw [phase_two fpPt (s-δ) (s+t) (sub2 u (scale2 δ centerPoint)) (add2 u v)]
    change sub2 y (phaseAt m x) = _
    rw [← h]
    apply Prod.ext <;> simp only [sub2] <;> grind only

theorem clean_ports (fine : Precision I.problem p q L) (δ : Rat) :
    let s := charged reg a j 0 p q
    let t := charged reg a j 1 p q
    let u := firstMoment reg a j 0 p q
    let v := firstMoment reg a j 1 p q
    let w := sub2 u (scale2 δ centerPoint)
    ∃ m, ModelPortValues CanB.footP (height I H) 1 CanB.e0 (clean z.localSpeed m δ)
      (sourcePhases (lP CanB.footP 1 atlas) (s-δ) (s+t) w.1 w.2 (add2 u v).1 (add2 u v).2) := by
  intro s t u v w
  have foot (i : Nat) (hi : i < 3) : lP CanB.footP 1 atlas i = fpPt i :=
    lP_small_footprint _ _ _ canonical_footprint _ (by omega)
  rw [sourcePhases_congr _ fpPt foot]
  obtain ⟨m,hm⟩ := common z fine
  refine ⟨m,?_⟩
  intro c hc
  have cornerAt (l : Fin 3) (r : Nat)
      (hr : SectionJ.Labels.labelAt (SectionH.CountingExterior.ExteriorMesh.F0 (bridgeFace c)) l = r)
      (endpt : r = c ∨ r = FanPath.start c) :
      clean z.localSpeed m δ (bridgeFace c) l =
      phaseAt ((sourcePhases fpPt (s-δ) (s+t) w.1 w.2 (add2 u v).1 (add2 u v).2).getD c
        (0,(0,0))) (corner (ideal (bridgeFace c)) l) := by
    rw [clean,bridge_side c hc,port_label hc hr,port_speed z (canonical reg a j) hc hr endpt]
    exact compensate s t u v _ _ m δ _ hc (hm c hc r endpt)
  obtain ⟨l,r⟩ := root_labels hc
  refine ⟨0,2,by decide,(port_label hc l).trans (foot c hc).symm,?_,
    cornerAt _ _ l (.inl rfl), cornerAt _ _ r (.inr rfl)⟩
  exact (port_zero I H hc l hc).trans (port_zero I H hc r (FanPath.ends hc).1).symm

end
end Bridge.Forward
