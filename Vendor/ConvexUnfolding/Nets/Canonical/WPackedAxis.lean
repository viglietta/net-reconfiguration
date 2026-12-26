module

public import ConvexUnfolding.Nets.Canonical.WProfileSound
public import ConvexUnfolding.Nets.Canonical.WRowGauge
public import ConvexUnfolding.Nets.Canonical.WSignedMovingAxis
public import ConvexUnfolding.Nets.Canonical.WKeyPolynomials
public import ConvexUnfolding.Nets.Canonical.WNearTransfer

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The packed row of each prescribed edge and corner comparison
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep

noncomputable section

theorem w_unpack_row (a b i j tag : Nat) (ha : a<2048) (hb : b<2048)
    (hi : i<3) (hj : j<3) (ht : tag<12) :
    let c := wPackedRow a b i j tag
    dA c=a ∧ dB c=b ∧ dI c=i ∧ dJ c=j ∧ dAf c=tag/6 ∧ dK c=tag/2%3 ∧
      dSg c=(if tag%2=0 then 1 else 0) := by
  intro c
  let sg := if tag%2=0 then 1 else 0
  let t := tag/2%3+3*sg
  let u := tag/6+2*t
  let v := j+3*u
  let w := i+3*v
  let z := b+2048*w
  have digit (x m q : Nat) (hm : x<m) : (x+m*q)%m=x ∧ (x+m*q)/m=q := by
    constructor
    · rw [Nat.add_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hm]
    · rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hm,Nat.zero_add]
  obtain ⟨aa,qq⟩ := digit a 2048 z ha
  obtain ⟨bb,ww⟩ := digit b 2048 w hb
  obtain ⟨ii,vv⟩ := digit i 3 v hi
  obtain ⟨jj,uu⟩ := digit j 3 u hj
  obtain ⟨ff,tt⟩ := digit (tag/6) 2 t (by omega)
  obtain ⟨kk,ss⟩ := digit (tag/2%3) 3 sg (Nat.mod_lt _ (by decide))
  have h1 : c/2048=z := qq
  have h2 : c/4194304=w := (Nat.div_div_eq_div_mul c 2048 2048).symm.trans (by rw [h1]; exact ww)
  have h3 : c/12582912=v := (Nat.div_div_eq_div_mul c 4194304 3).symm.trans (by rw [h2]; exact vv)
  have h4 : c/37748736=u := (Nat.div_div_eq_div_mul c 12582912 3).symm.trans (by rw [h3]; exact uu)
  have h5 : c/75497472=t := (Nat.div_div_eq_div_mul c 37748736 2).symm.trans (by rw [h4]; exact tt)
  have h6 : c/226492416=sg := (Nat.div_div_eq_div_mul c 75497472 3).symm.trans (by rw [h5]; exact ss)
  exact ⟨aa,by change c/2048%2048=b; rw [h1]; exact bb,by change c/4194304%3=i; rw [h2]; exact ii,
    by change c/12582912%3=j; rw [h3]; exact jj,by change c/37748736%2=tag/6; rw [h4]; exact ff,
    by change c/75497472%3=tag/2%3; rw [h5]; exact kk,h6⟩

def wAxisDiff (Q V : Nat → Nat → Point Rat) (a b tag i j : Nat) : Rat :=
  let f := if tag/6=0 then a else b
  let k := tag/2%3
  let sg : Rat := if tag%2=0 then 1 else -1
  sg*compRow (sub (Q f ((k+1)%3)) (Q f k)) (sub (V f ((k+1)%3)) (V f k))
    (sub (Q b j) (Q a i)) (sub (V b j) (V a i))

theorem w_packed_diff (fc : Nat → Tri3) (V : Nat → Nat → Point Rat) (a b i j tag : Nat)
    (ha : a<2048) (hb : b<2048) (hi : i<3) (hj : j<3) (ht : tag<12) :
    rowC fc V (wPackedRow a b i j tag)=wAxisDiff (cpt fc) V a b tag i j := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := w_unpack_row a b i j tag ha hb hi hj ht
  simp only [rowC,rowVal,h0,h1,h2,h3,h4,h5,h6,wAxisDiff]
  by_cases h : tag%2=0 <;> simp [h]

theorem w_integer_axis_value (fc : Nat → Tri3) (a b i j tag : Nat) :
    wAxisValue (cpt fc) a b tag i j=
      (isd (wNearAxis fc a b (tag+2)) (pt (cid fc a i)) (pt (cid fc b j)) : Rat) := by
  have h0 : tag+2≠0 := by omega
  have h1 : tag+2≠1 := by omega
  simp only [wAxisValue,wNearAxis,h0,h1,ite_false,Nat.add_sub_cancel,cpt,cid,toQ,isd,pdet,sub]
  by_cases h : tag%2=0 <;> simp only [h,ite_true,ite_false,Rat.intCast_sub,Rat.intCast_mul] <;> grind

theorem w_packed_base_zero (fc : Nat → Tri3) (a b i j tag : Nat)
    (ha : a<2048) (hb : b<2048) (hi : i<3) (hj : j<3) (ht : tag<12)
    (hz : isd (wNearAxis fc a b (tag+2)) (pt (cid fc a i)) (pt (cid fc b j))=0) :
    wRowBase fc (wPackedRow a b i j tag)=0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,_⟩ := w_unpack_row a b i j tag ha hb hi hj ht
  have he := w_integer_axis_value fc a b i j tag
  rw [hz] at he
  simp only [wRowBase,h0,h1,h2,h3,h4,h5]
  unfold wAxisValue at he
  by_cases h : tag%2=0
  · simpa only [h,ite_true,Rat.one_mul,Rat.intCast_zero] using he
  · simp only [h,ite_false,Rat.intCast_zero] at he
    exact (Rat.mul_eq_zero.mp he).resolve_left (by decide)

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_unpack_row
#print axioms ConvexUnfolding.SectionJ.Canonical.w_integer_axis_value
#print axioms ConvexUnfolding.SectionJ.Canonical.w_packed_diff
