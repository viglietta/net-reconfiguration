module

public import ConvexUnfolding.Nets.Canonical.WFieldGauge
public import ConvexUnfolding.Nets.Canonical.RowWitness

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Transporting packed and virtual rows through the W normalization
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

noncomputable section

def wAffineField (fc : Nat → Tri3) (V : Nat → Nat → Point Rat) (α β : Point Rat) (g k : Nat) :=
  add (V g k) (caff α β (cpt fc g k))

def wRowBase (fc : Nat → Tri3) (c : Nat) : Rat :=
  let f := if dAf c=0 then dA c else dB c
  pdet (sub (cpt fc f ((dK c+1)%3)) (cpt fc f (dK c)))
    (sub (cpt fc (dB c) (dJ c)) (cpt fc (dA c) (dI c)))

theorem w_row_gauge (fc : Nat → Tri3) (V : Nat → Nat → Point Rat)
    (α β : Point Rat) (c : Nat) (hz : wRowBase fc c=0) :
    rowC fc (wAffineField fc V α β) c=rowC fc V c := by
  simp only [rowC,rowVal,wAffineField,sub_add4,caff_sub]
  rw [compRow_caff _ _ _ _ _ hz]

theorem w_virtual_gauge (fc : Nat → Tri3) (V : Nat → Nat → Point Rat)
    (α β : Point Rat) (v : VRow) (ht : cpt fc v.1 v.2.2.1=cpt fc v.2.1 v.2.2.2.1) :
    vrC (wAffineField fc V α β) v=vrC V v := by
  unfold vrC vrowVal wAffineField
  rw [ht]
  congr 1
  apply Prod.ext <;> simp only [sub,add] <;> grind

theorem w_matched_row (fc : Nat → Tri3) (U V : Nat → Nat → Point Rat)
    (α β : Point Rat) (n c : Nat) (ha : dA c<n) (hb : dB c<n)
    (hf : ∀ h k, h<n → k<3 → U h k=add (V h k) (caff α β (cpt fc h k)))
    (hz : wRowBase fc c=0) : rowC fc U c=rowC fc V c :=
  (rowC_congr_bounded fc U (wAffineField fc V α β) n c ha hb hf).trans (w_row_gauge fc V α β c hz)

theorem w_matched_virtual (fc : Nat → Tri3) (U V : Nat → Nat → Point Rat)
    (α β : Point Rat) (n : Nat) (v : VRow) (ha : v.1<n) (hb : v.2.1<n)
    (hi : v.2.2.1<3) (hj : v.2.2.2.1<3)
    (hf : ∀ h k, h<n → k<3 → U h k=add (V h k) (caff α β (cpt fc h k)))
    (ht : cpt fc v.1 v.2.2.1=cpt fc v.2.1 v.2.2.2.1) : vrC U v=vrC V v :=
  (vrC_congr_bounded U (wAffineField fc V α β) n v ha hb hi hj hf).trans (w_virtual_gauge fc V α β v ht)

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_matched_row
#print axioms ConvexUnfolding.SectionJ.Canonical.w_matched_virtual
