import Bridge.ChainBox
import Bridge.GuardLocal

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.GuardBox
open ConvexUnfolding SectionI SectionI.TheoremT SectionI.PropW SectionI.ReliefSelection
open SectionH.FixedSupport SectionH.FixedSupport.Cert SectionC.DyadicBounds
open SingleCut Chain.Cuts Lean.Grind
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 15000

private theorem coord_unit (i J T : Nat) (hj : 1 ≤ J) (le : J ≤ T) :
    0 ≤ Baseline.coord i J T ∧ Baseline.coord i J T ≤ 1 := by
  obtain ⟨a,b⟩ := Baseline.range i J T hj le
  have t : 0 < (T:Rat) := by exact_mod_cast (Nat.le_trans hj le : 1 ≤ T)
  have s := Rat.mul_pos (Rat.mul_pos (baselineK_facts i).1 (power_pos 93)) (Rat.inv_pos.mpr t)
  rw [Rat.div_def] at a
  grind only

theorem record_box (N J T j : Nat) (hj : 1 ≤ J) (le : J ≤ T)
    (r : VRec) (d : Rat) (hrj : vtab[j]? = some r) (valid : DOk glob r d) :
    let pt := r.pt glob (1/(T:Rat)) (Baseline.coord 0 J T) (Baseline.coord 1 J T)
      (Baseline.coord 2 J T) (reliefEpsilon N T) d
    RBox ⟨pt.x,pt.y,pt.z⟩ := by
  intro pt
  have hTn := Nat.le_trans hj le
  obtain ⟨hd0,hdm⟩ := valid
  have hok := boxRecOK_of j r hrj
  simp only [boxRecOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hxp, hxn⟩, hyp⟩, hyn⟩, hh⟩, hdmD⟩ := hok
  have hdx : (0:Rat) < (glob.dx:Rat) := by exact_mod_cast glob_dx
  have hdh : (0:Rat) < (glob.dh:Rat) := by exact_mod_cast glob_dh
  have hdD : (0:Rat) < (glob.dD:Rat) := by exact_mod_cast (show 0 < glob.dD by decide +kernel)
  have c2 : ((2*glob.dx : Nat) : Rat)=2*(glob.dx:Rat) := by push_cast; rfl
  refine ⟨?_, ?_, ?_⟩
  · show (((r.x.val:Int):Rat)*(1/(glob.dx:Rat))).abs ≤ 2
    apply abs_scale _ _ _ hdx
    rw [← c2]; exact sp_bound _ _ hxp hxn
  · show (((r.y.val:Int):Rat)*(1/(glob.dx:Rat))).abs ≤ 2
    apply abs_scale _ _ _ hdx
    rw [← c2]; exact sp_bound _ _ hyp hyn
  ·
    have u0 := coord_unit 0 J T hj le
    have u1 := coord_unit 1 J T hj le
    have u2 := coord_unit 2 J T hj le
    have hT1' : (1:Rat) ≤ (T:Rat) := by exact_mod_cast hTn
    have hTpos : (0:Rat) < (T:Rat) := by grind
    have ht3 : 0 ≤ 1/(T:Rat) ∧ 1/(T:Rat) ≤ 1 := by
      have hi := Rat.inv_pos.mpr hTpos
      refine ⟨by rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt hi, ?_⟩
      have h := Rat.mul_le_mul_of_nonneg_right hT1' (Rat.le_of_lt hi)
      rw [Rat.one_mul, Rat.mul_inv_cancel _ (Rat.ne_of_gt hTpos)] at h
      rw [Rat.div_def, Rat.one_mul]; exact h
    obtain ⟨he0, he1⟩ := reliefEpsilon_bounds N T (by omega)
    show ((((r.h0.val:Int):Rat)+1/(T:Rat)*((r.g.val:Int):Rat)+
        Baseline.coord 0 J T*((r.b0.val:Int):Rat)+Baseline.coord 1 J T*((r.b1.val:Int):Rat)+
        Baseline.coord 2 J T*((r.b2.val:Int):Rat))*(1/(glob.dh:Rat))+
      ((1/(T:Rat)/power 768)*reliefEpsilon N T)*d).abs ≤ 4

    have hsum : (((r.h0.val:Int):Rat)+1/(T:Rat)*((r.g.val:Int):Rat)+
        Baseline.coord 0 J T*((r.b0.val:Int):Rat)+Baseline.coord 1 J T*((r.b1.val:Int):Rat)+
        Baseline.coord 2 J T*((r.b2.val:Int):Rat)).abs ≤ 2*(glob.dh:Rat) := by
      have a0 := sp_abs r.h0
      have a1 := Rat.le_trans (abs_mul_unit _ _ (abs_unit_of _ ht3.1 ht3.2)) (sp_abs r.g)
      have a2 := Rat.le_trans (abs_mul_unit _ _ (abs_unit_of _ u0.1 u0.2)) (sp_abs r.b0)
      have a3 := Rat.le_trans (abs_mul_unit _ _ (abs_unit_of _ u1.1 u1.2)) (sp_abs r.b1)
      have a4 := Rat.le_trans (abs_mul_unit _ _ (abs_unit_of _ u2.1 u2.2)) (sp_abs r.b2)
      have hhq : ((r.h0.p+r.h0.n+(r.g.p+r.g.n)+(r.b0.p+r.b0.n)+(r.b1.p+r.b1.n)+(r.b2.p+r.b2.n) : Nat) : Rat) ≤
          ((2*glob.dh : Nat) : Rat) := by exact_mod_cast hh
      push_cast at hhq
      have t1 := abs_add_le (((r.h0.val:Int):Rat)+1/(T:Rat)*((r.g.val:Int):Rat)+
        Baseline.coord 0 J T*((r.b0.val:Int):Rat)+Baseline.coord 1 J T*((r.b1.val:Int):Rat))
        (Baseline.coord 2 J T*((r.b2.val:Int):Rat))
      have t2 := abs_add_le (((r.h0.val:Int):Rat)+1/(T:Rat)*((r.g.val:Int):Rat)+
        Baseline.coord 0 J T*((r.b0.val:Int):Rat)) (Baseline.coord 1 J T*((r.b1.val:Int):Rat))
      have t3 := abs_add_le (((r.h0.val:Int):Rat)+1/(T:Rat)*((r.g.val:Int):Rat))
        (Baseline.coord 0 J T*((r.b0.val:Int):Rat))
      have t4 := abs_add_le ((r.h0.val:Int):Rat) (1/(T:Rat)*((r.g.val:Int):Rat))
      grind
    have hA := abs_scale _ _ _ hdh hsum

    have hd7 : d ≤ 7 := by
      have h1 : ((r.dm:Nat):Rat) ≤ ((7*glob.dD : Nat):Rat) := by exact_mod_cast hdmD
      push_cast at h1
      have h2 : d*(glob.dD:Rat) ≤ 7*(glob.dD:Rat) := Rat.le_trans hdm h1
      by_cases h : d ≤ 7
      · exact h
      · have h3 : 7 < d := by grind
        have := Rat.mul_lt_mul_of_pos_right h3 hdD
        grind
    have hp768 : 1 ≤ power 768 := power_one_le 768
    have hs1 : 0 ≤ 1/(T:Rat)/power 768 ∧ 1/(T:Rat)/power 768 ≤ 1 := by
      have hi := Rat.inv_pos.mpr (power_pos 768)
      have hle : (power 768)⁻¹ ≤ 1 := by
        have h := Rat.mul_le_mul_of_nonneg_right hp768 (Rat.le_of_lt hi)
        rw [Rat.one_mul, Rat.mul_inv_cancel _ (Rat.ne_of_gt (power_pos 768))] at h; exact h
      rw [Rat.div_def (1/(T:Rat))]
      refine ⟨Rat.mul_nonneg ht3.1 (Rat.le_of_lt hi), ?_⟩
      have := Rat.mul_le_mul_of_nonneg_right ht3.2 (Rat.le_of_lt hi)
      grind
    have he8 : reliefEpsilon N T ≤ 1/8 := by
      have : (1:Rat)/power 260 ≤ 1/8 := by decide +kernel
      exact Rat.le_trans he1 this
    have hB : 0 ≤ ((1/(T:Rat)/power 768)*reliefEpsilon N T)*d ∧
        ((1/(T:Rat)/power 768)*reliefEpsilon N T)*d ≤ 1 := by
      have m0 := Rat.mul_nonneg hs1.1 he0
      have m1 : (1/(T:Rat)/power 768)*reliefEpsilon N T ≤ 1/8 := by
        have := Rat.mul_le_mul_of_nonneg_right hs1.2 he0
        grind
      refine ⟨Rat.mul_nonneg m0 hd0, ?_⟩
      have k1 := Rat.mul_le_mul_of_nonneg_right m1 hd0
      have k2 := Rat.mul_le_mul_of_nonneg_left hd7 (show (0:Rat) ≤ 1/8 by decide +kernel)
      grind
    have hBa : (((1/(T:Rat)/power 768)*reliefEpsilon N T)*d).abs ≤ 1 :=
      abs_le_of _ _ (by grind) hB.2
    have := abs_add_le ((((r.h0.val:Int):Rat)+1/(T:Rat)*((r.g.val:Int):Rat)+
        Baseline.coord 0 J T*((r.b0.val:Int):Rat)+Baseline.coord 1 J T*((r.b1.val:Int):Rat)+
        Baseline.coord 2 J T*((r.b2.val:Int):Rat))*(1/(glob.dh:Rat)))
      (((1/(T:Rat)/power 768)*reliefEpsilon N T)*d)
    grind

variable {n : Nat} (p q N H : Nat) (I : Instance n)

theorem outside (i : Nat) (hi : i < 901) :
    RBox (points I.problem p q (fixedHeights N H I)
      (HullLabels.shift (Sequence.flags I.problem) i)) := by
  have hj : 1 ≤ FixedReference.J I := LoadScale.J_positive _ _ _
  have le : FixedReference.J I ≤ Padded.T I.problem := LoadScale.J_le _ _ _
  obtain ⟨_,_,_,_,_,_,eq,_⟩ := FixedReference.fixed N _ _ H hj le
  obtain ⟨lookup,valid⟩ := FixedReference.record H i hi
  have b := record_box N _ _ _ hj le _ _ lookup valid
  obtain ⟨x,y,z⟩ := b
  obtain ⟨pos,height⟩ := reference p q N H I i hi
  refine ⟨?_,?_,?_⟩
  · have e := congrArg Prod.fst pos
    dsimp only [GuardTransfer.xy] at e
    rw [e]
    simp only [Ext.fpPt,Ext.fpX,List.getD_eq_getElem?_getD,lookup,Option.getD_some,Rat.div_def]
    simpa only [VRec.pt,Rat.div_def,Rat.one_mul] using x
  · have e := congrArg Prod.snd pos
    dsimp only [GuardTransfer.xy] at e
    rw [e]
    simp only [Ext.fpPt,Ext.fpY,List.getD_eq_getElem?_getD,lookup,Option.getD_some,Rat.div_def]
    simpa only [VRec.pt,Rat.div_def,Rat.one_mul] using y
  · rw [height,eq i hi]
    exact z

theorem all {L : Nat} (fine : Chain.Precision I.problem p q L)
    (i : Nat) (hi : i < HullLabels.vertices (Sequence.flags I.problem)) :
    RBox (points I.problem p q (fixedHeights N H I) i) := by
  by_cases h : i < 3+Padded.count I.problem
  · exact variable_box fine _ _ h
  · let v := i-Padded.count I.problem
    have lim : v < 901 := by
      rw [HullLabels.vertices,ColumnFaces.number,Sequence.flags_count] at hi
      unfold v; omega
    have addr : HullLabels.shift (Sequence.flags I.problem) v = i := by
      change fixed I.problem v = _
      rw [fixed_value,ite_eq_right (by unfold v; omega)]
      unfold v; omega
    rw [←addr]
    exact outside p q N H I _ lim

end
end Bridge.GuardBox
