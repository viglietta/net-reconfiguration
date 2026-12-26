import Bridge.ChainFanCap
import ConvexUnfolding.Nets.Tables.RootBaselinePolynomial

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Chain.Cuts.FanPath
open ConvexUnfolding
open SectionC.FixedGuardConstruction (sourceShift)
open SectionC.DyadicBounds (power)
open SectionH.CountingExterior.ExteriorMesh (F0)
open SectionH.FixedSupport
open SectionH.FixedSupport.Cert (vtab glob)
open SectionI SectionI.Ext SectionI.Fib
open SectionJ.Registered (heightRecord)
open SectionK.RootHelpers SectionK.RootBaseline
open SingleCut
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 16000
variable {n : Nat} (I : Instance n) (p q N H : Nat)

theorem read_height {w : Nat} (hw : w < 901) :
    high I.problem p q (fixedHeights N H I) w =
      (FixedReference.point N (FixedReference.J I) (Padded.T I.problem) H w).z := by
  have hj : 1 ≤ FixedReference.J I := LoadScale.J_positive _ _ _
  have le : FixedReference.J I ≤ Padded.T I.problem := LoadScale.J_le _ _ _
  obtain ⟨_,_,_,_,_,_,eq,_⟩ := FixedReference.fixed N _ _ H hj le
  have z := (reference p q N H I w hw).2
  exact z.trans (congrArg (fun r => r.z) (eq w hw))

private theorem select_height (c : Nat) (hc : c<3) (R : Nat → Rat) (p D B U a b d : Rat)
    (h0 : a*p*D=(if c=0 then U else 0)) (h1 : b*p*D=(if c=1 then U else 0))
    (h2 : d*p*D=(if c=2 then U else 0)) :
    (B+R 0*p*a+R 1*p*b+R 2*p*d)*D=B*D+R c*U := by
  have eqn : (B+R 0*p*a+R 1*p*b+R 2*p*d)*D=
      B*D+R 0*(a*p*D)+R 1*(b*p*D)+R 2*(d*p*D) := by grind
  rw [eqn,h0,h1,h2]
  rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl <;> simp [Rat.add_zero]

private theorem evaluate (c : Nat) (hc : c < 3) (r : VRec) (R : Nat → Rat) (a e d U : Rat)
    (hd : DOk glob r d) (hdm : r.dm = 0) (hg : r.g.val = 0)
    (h0 : (r.b0.val:Rat)*power 350*(1/(glob.dh:Rat)) = (if c=0 then U else 0))
    (h1 : (r.b1.val:Rat)*power 350*(1/(glob.dh:Rat)) = (if c=1 then U else 0))
    (h2 : (r.b2.val:Rat)*power 350*(1/(glob.dh:Rat)) = (if c=2 then U else 0)) :
    (r.pt glob a (R 0*power 350) (R 1*power 350) (R 2*power 350) e d).z =
      (r.h0.val:Rat)*(1/(glob.dh:Rat)) + R c*U := by
  have hh := hd.2
  have hd0 := hd.1
  rw [hdm,show (glob.dD:Rat)=65536 by rfl] at hh
  have dz : d = 0 := by change d*65536 ≤ 0 at hh; grind only
  simp only [VRec.pt,dz,hg,Rat.intCast_zero,Rat.mul_zero,Rat.add_zero]
  exact select_height c hc R _ _ _ _ _ _ _ h0 h1 h2

theorem selected {c w : Nat} (hc : c < 3) (h : coefficientCheck c w = true) :
    high I.problem p q (fixedHeights N H I) w =
      baseHeight w + baseRise c (FixedReference.J I) (Padded.T I.problem)*response c w := by
  unfold coefficientCheck at h
  obtain ⟨hw,hdm,hg,h0,h1,h2⟩ := _root_.of_decide_eq_true h
  let r := heightRecord w
  obtain ⟨read,hd⟩ := FixedReference.record H w (by omega)
  have hrec : fixedRecord w = r := by
    simp only [fixedRecord,List.getD_eq_getElem?_getD,read,Option.getD_some,r]
  rw [hrec] at hdm hg h0 h1 h2
  rw [read_height I p q N H (by omega),baseHeight,hrec]
  exact evaluate c hc r (fun i => baseRise i (FixedReference.J I) (Padded.T I.problem))
    (1/(Padded.T I.problem:Rat)) (ReliefSelection.reliefEpsilon N (Padded.T I.problem))
    _ _ hd hdm hg h0 h1 h2

private theorem gram_faces (c : Nat) (hc : c<3) (P : Nat → Q2) (H : Nat → Rat) :
    gramCycle (fun q => gradient P H (F0 q)) (fixedPairs (L43.baseOf c))=
      starCurv P (faces c) H := by
  have tab : (List.range 3).all (fun i => (fixedPairs (L43.baseOf i)).isPerm (cycPairs (ring i)))=true := by
    decide +kernel
  have eqp := List.isPerm_iff.mp (List.all_eq_true.mp tab c (List.mem_range.mpr hc))
  rw [gramCycle_perm _ eqp]
  simp only [gramCycle,starCurv,curvB,faces,cycPairs_map,List.map_map,Function.comp_def]

theorem upper_gradient (P : Nat → Q2) (h : Nat → Rat) :
    upperGrad P h 0 = fun z => gradient P h (F0 z) := by
  have id0 : sourceShift 0 = id := funext unshift
  funext z
  simp only [upperGrad,id0,Function.comp_id]

theorem baseline {c : Nat} (hc : c<3) :
    gramCycle (upperGrad G4.pt (high I.problem p q (fixedHeights N H I)) 0)
      (fixedPairs (L43.baseOf c)) = baseCharge c (FixedReference.J I) (Padded.T I.problem) := by
  let HH := high I.problem p q (fixedHeights N H I)
  let K := fun w => baseHeight w+baseRise c (FixedReference.J I) (Padded.T I.problem)*response c w
  rw [upper_gradient,gram_faces _ hc,baseCharge,← baseline_polynomial c hc]
  have eqg (f : Nat × Nat × Nat) (hf : f∈faces c) : gradient G4.pt HH f=gradient G4.pt K f := by
    have h (w : Nat) (hw : w∈[f.1,f.2.1,f.2.2]) :=
      selected I p q N H hc (baseline_vertex_check hc hf hw)
    have h0 := h f.1 (by simp)
    have h1 := h f.2.1 (by simp)
    have h2 := h f.2.2 (by simp)
    simp only [gradient,HH,K,h0,h1,h2]
  change starCurv G4.pt (faces c) HH=starCurv G4.pt (faces c) K
  unfold starCurv curvB
  congr 2
  apply List.map_congr_left
  intro fg hfg
  obtain ⟨h1,h2⟩ := mem_cycPairs _ _ hfg
  rw [eqg _ h1,eqg _ h2]

end
end Bridge.Chain.Cuts.FanPath
