module

public import ConvexUnfolding.Nets.Canonical.WSelectedGauge
public import ConvexUnfolding.Nets.Canonical.WRowGauge
public import ConvexUnfolding.Nets.Canonical.RowMargin

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Packed and virtual rows in the physical W frame
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem w_profile_physical_row (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (d : WSelectedLayout x o)
    (L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (hl : SectionJ.Fib.RefTreeGeometry (canonicalInput x d.part) (viewPoint x (canonicalA x d.part) (canonicalG x) o) L)
    (hf : FirstOrderField (canonicalInput x d.part).length (DeterministicTreeChecker.parent (canonicalInput x d.part))
      (DeterministicTreeChecker.left (canonicalInput x d.part)) (DeterministicTreeChecker.right (canonicalInput x d.part))
      L (viewHeight x (canonicalA x d.part) (canonicalG x) o) U)
    (c : Nat) (ha : dA c<d.n) (hb : dB c<d.n) (hz : wRowBase d.fc c=0)
    (h : rowMargin (srcT x)/2<rowC d.fc (fieldAt d.fc d.steps (wSelectedHeight x o)) c) :
    rowMargin (srcT x)/2<rowC d.fc (wSelectedField d L U) c := by
  obtain ⟨α,β,hg⟩ := w_selected_gauge x src hx o d L U hl hf
  rw [w_matched_row d.fc _ _ α β d.n c ha hb (fun f k hh hk => hg f hh k hk) hz]
  exact h

theorem w_profile_physical_virtual (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (d : WSelectedLayout x o)
    (L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (hl : SectionJ.Fib.RefTreeGeometry (canonicalInput x d.part) (viewPoint x (canonicalA x d.part) (canonicalG x) o) L)
    (hf : FirstOrderField (canonicalInput x d.part).length (DeterministicTreeChecker.parent (canonicalInput x d.part))
      (DeterministicTreeChecker.left (canonicalInput x d.part)) (DeterministicTreeChecker.right (canonicalInput x d.part))
      L (viewHeight x (canonicalA x d.part) (canonicalG x) o) U)
    (v : VRow) (ha : v.1<d.n) (hb : v.2.1<d.n) (hi : v.2.2.1<3) (hj : v.2.2.2.1<3)
    (hz : cpt d.fc v.1 v.2.2.1=cpt d.fc v.2.1 v.2.2.2.1)
    (h : rowMargin (srcT x)/2<vrC (fieldAt d.fc d.steps (wSelectedHeight x o)) v) :
    rowMargin (srcT x)/2<vrC (wSelectedField d L U) v := by
  obtain ⟨α,β,hg⟩ := w_selected_gauge x src hx o d L U hl hf
  rw [w_matched_virtual d.fc _ _ α β d.n v ha hb hi hj (fun f k hh hk => hg f hh k hk) hz]
  exact h

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_profile_physical_row
#print axioms ConvexUnfolding.SectionJ.Canonical.w_profile_physical_virtual
