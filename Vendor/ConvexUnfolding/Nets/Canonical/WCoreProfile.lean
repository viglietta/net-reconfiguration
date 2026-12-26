module

public import ConvexUnfolding.Nets.Canonical.WPairSweep
public import ConvexUnfolding.Nets.Canonical.WGluedClassData

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Comparing all nine corner pairs in a touching W core entry

An entry gives a directed edge axis and, for each zero comparison, either an
index into the original positive-row tables or a glued-corner identity. Each
remaining equality has a matched corner on one fixed side of the pair. The
three virtual comparisons have a fixed integer axis and a unique zero pair.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.FlatSep ConvexUnfolding.SectionI.PropW.IdentCheck

noncomputable section

def wPackedRow (a b i j tag : Nat) : Nat :=
  a+2048*(b+2048*(i+3*(j+3*(tag/6+2*(tag/2%3+3*(if tag%2=0 then 1 else 0))))))

def wMate (rep : Nat → Nat → Nat) (a i b : Nat) : Bool :=
  (List.range 3).any (fun j => rep a i==rep b j)

def wIdentity (rep : Nat → Nat → Nat) (a b i j tag : Nat) : Bool :=
  let af := tag/6
  let k := tag/2%3
  let l := (k+1)%3
  let f := if af=0 then a else b
  let t := if af=0 then b else a
  let c := if af=0 then i else j
  let d := if af=0 then j else i
  (rep a i==rep b j) || (((c==k) || (c==l)) && ((rep t d==rep f k) || (rep t d==rep f l)))

def wProfileCell (fc : Nat → Tri3) (rep : Nat → Nat → Nat) (lookup : Nat → Nat) (m a b code i j : Nat) : Bool :=
  let tag := code%16
  let u := wNearAxis fc a b (tag+2)
  let gap := isd u (pt (cid fc a i)) (pt (cid fc b j))
  let row := (code >>> (5+15*(3*i+j)))%32768
  decide (0<gap) || ((gap==0) &&
    ((decide (0<row ∧ row≤m ∧ lookup (row-1)=wPackedRow a b i j tag)) ||
     (wIdentity rep a b i j tag && (if code/16%2=0 then wMate rep a i b else wMate rep b j a))))

def wVirtualProfile (fc : Nat → Tri3) (v : VRow) (a b : Nat) : Bool :=
  let u : IPt := (v.2.2.2.2.1,v.2.2.2.2.2.1)
  decide (v.1=a ∧ v.2.1=b ∧ v.2.2.1<3 ∧ v.2.2.2.1<3) &&
    (List.range 3).all fun i => (List.range 3).all fun j =>
      let x := pt (cid fc a i)
      let y := pt (cid fc b j)
      if i=v.2.2.1 ∧ j=v.2.2.2.1 then decide (x=y) else decide (0<isd u x y)

theorem w_virtual_common_point (fc : Nat → Tri3) (v : VRow) (a b : Nat)
    (h : wVirtualProfile fc v a b=true) (hi : v.2.2.1<3) (hj : v.2.2.2.1<3) :
    pt (cid fc a v.2.2.1)=pt (cid fc b v.2.2.2.1) := by
  have cells := (Bool.and_eq_true_iff.mp h).2
  have cell := List.all_eq_true.mp (List.all_eq_true.mp cells _ (List.mem_range.mpr hi)) _ (List.mem_range.mpr hj)
  simpa using cell

def wCoreProfile (fc : Nat → Tri3) (rep : Nat → Nat → Nat) (lookup : Nat → Nat) (m nv : Nat)
    (vr : Nat → VRow) (c : CoreE) (code : Nat) : Bool :=
  let a := min c.1 c.2.1
  let b := max c.1 c.2.1
  let tag := code%16
  if tag<12 then
    (List.range 3).all fun i => (List.range 3).all fun j => wProfileCell fc rep lookup m a b code i j
  else decide (tag-12<nv) && wVirtualProfile fc (vr (tag-12)) a b

/-- In the developed layout every identity comparison evaluates exactly to zero. -/
theorem w_identity_zero (Q : Nat → Nat → Point Rat) (rep : Nat → Nat → Nat)
    (a b i j tag : Nat) (hi : i<3) (hj : j<3)
    (hg : ∀ f h, (f=a ∨ f=b) → (h=a ∨ h=b) → ∀ k l, k<3 → l<3 →
      rep f k=rep h l → Q f k=Q h l) (hc : wIdentity rep a b i j tag=true) :
    let f := if tag/6=0 then a else b
    let k := tag/2%3
    pdet (sub (Q f ((k+1)%3)) (Q f k)) (sub (Q b j) (Q a i))=0 := by
  intro f k
  have hk : k<3 := Nat.mod_lt _ (by decide)
  have hl : (k+1)%3<3 := Nat.mod_lt _ (by decide)
  have hsame : ∀ u v : Point Rat, pdet (sub v u) (sub v u)=0 ∧ pdet (sub v u) (sub u v)=0 := by
    intro u v
    unfold pdet sub
    grind
  have heq : ∀ u v : Point Rat, pdet u (sub v v)=0 := by intro u v; unfold pdet sub; grind
  have onEdge (F T c d : Nat) (hF : F=a ∨ F=b) (hT : T=a ∨ T=b) (hd : d<3)
      (hc : c=k ∨ c=(k+1)%3) (hm : rep T d=rep F k ∨ rep T d=rep F ((k+1)%3)) :
      let E := sub (Q F ((k+1)%3)) (Q F k)
      pdet E (sub (Q T d) (Q F c))=0 ∧ pdet E (sub (Q F c) (Q T d))=0 := by
    intro E
    have hp : Q T d=Q F k ∨ Q T d=Q F ((k+1)%3) :=
      hm.imp (hg T F hT hF d k hd hk) (hg T F hT hF d ((k+1)%3) hd hl)
    rcases hc with hc|hc <;> rcases hp with hp|hp <;> rw [hc,hp]
    all_goals first | exact ⟨heq _ _,heq _ _⟩ | exact hsame _ _ | exact ⟨(hsame _ _).2,(hsame _ _).1⟩
  unfold wIdentity at hc
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hc
  rcases hc with he|he
  · rw [hg a b (Or.inl rfl) (Or.inr rfl) i j hi hj he]
    exact heq _ _
  · by_cases h : tag/6=0
    · simp only [h,ite_true] at he
      simpa only [f,h,ite_true] using (onEdge a b i j (Or.inl rfl) (Or.inr rfl) hj he.1 he.2).1
    · simp only [h,ite_false] at he
      simpa only [f,h,ite_false] using (onEdge b a j i (Or.inr rfl) (Or.inl rfl) hi he.1 he.2).2

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_identity_zero
