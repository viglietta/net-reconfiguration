import Bridge.Obstruction
import Bridge.CornerBounds
import ConvexUnfolding.Nets.Fibers.CutTree

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.RootCut

open ConvexUnfolding TriangleSemantics PlaneRigidity RationalTreeDevelopment MaskAdapter
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.Hol ConvexUnfolding.SectionI.Fib.CP
open ConvexUnfolding.SectionI.Fib.CT

structure Sample where
  S : List Nat
  x : Nat
  y : Nat
  pos : Nat → Point Rat
  κ : Nat → Rat

def Sample.axis (g : Sample) := sub (g.pos g.y) (g.pos g.x)
def Sample.proj (g : Sample) (i : Nat) := dot g.axis (sub (g.pos i) (g.pos g.x))
def Sample.part (g : Sample) (xs : List Nat) :=
  (xs.map fun i => g.κ i * dot g.axis (sub (g.pos g.x) (g.pos i))).sum

private theorem as_sum (s : List Nat) (f : Nat → Rat) : lsum s f = (s.map f).sum := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp only [lsum,ih,List.map_cons,List.sum_cons]

def AtCut (m : Mesh) (mask : List Bool) (w : Rat) (g : Sample) : Prop :=
  ∃ (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (t B Fb : Rat) (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat)
    (S : List Nat) (nb : Nat → List Nat) (x y : Nat) (lam : Rat) (sL sR : P3),
    let C := CornerBounds.loss t B
    Unfolding (trIn m mask) X ∧
    CornerBounds.Bounds (trF m mask) X Lay V t (t*t*B) B B ∧ t ≤ 1 ∧
    1 ≤ Fb ∧ 2*C < w/64 ∧
    S.Nodup ∧ (∀ z ∈ S, (nb z).Nodup) ∧ (∀ z ∈ S, Cyclic lf z (nb z)) ∧
    (∀ z ∈ S, ∀ w ∈ S, w ∈ nb z → z ∈ nb w) ∧ x ∈ S ∧ y ∉ S ∧ y ∈ nb x ∧
    (∀ z ∈ S, ∀ w ∈ nb z, w ∉ S → ¬(z = x ∧ w = y) →
      u (lf z w) z = u (lf w z) z ∧ u (lf z w) w = u (lf w z) w) ∧
    (∀ z ∈ S, ∀ w ∈ nb z, w ∈ S → EdgeCompat pos u lf z w) ∧
    sq (sub (pos y) (pos x)) ≠ 0 ∧ sq (sub (pos y) (pos x)) < 32 ∧
    lf x y < trF m mask ∧ lf y x < trF m mask ∧ lf x y ≠ lf y x ∧ Perm3 sL ∧ Perm3 sR ∧
    corner (Lay (lf x y)) sL.1 = pos x ∧ corner (Lay (lf x y)) sL.2.1 = pos y ∧
    corner (Lay (lf y x)) sR.1 = pos y ∧ corner (Lay (lf y x)) sR.2.1 = pos x ∧
    V (lf x y) sL.1 = u (lf x y) x ∧ V (lf x y) sL.2.1 = u (lf x y) y ∧
    V (lf y x) sR.1 = u (lf y x) y ∧ V (lf y x) sR.2.1 = u (lf y x) x ∧
    0 < lam ∧ lam < 1 ∧ lam * (1536 * Fb) ≤ (w/64) ∧
    0 < orient (corner (X (lf x y)) sL.1) (corner (X (lf x y)) sL.2.1) (corner (X (lf x y)) sL.2.2) ∧
    0 < orient (corner (X (lf y x)) sR.1) (corner (X (lf y x)) sR.2.1) (corner (X (lf y x)) sR.2.2) ∧
    C < Dval Lay (lf x y) (lf y x) (place sL H2W.e1) (place sL H2W.e2) (place sR (lam, 1 - lam, 0)) ∧
    C < Dval Lay (lf x y) (lf y x) (place sL H2W.e2) (place sL H2W.e0) (place sR (lam, 1 - lam, 0)) ∧
    C < Dval Lay (lf y x) (lf x y) (place sR H2W.e1) (place sR H2W.e2) (place sL (1 - lam, lam, 0)) ∧
    C < Dval Lay (lf y x) (lf x y) (place sR H2W.e2) (place sR H2W.e0) (place sL (1 - lam, lam, 0)) ∧
    g = ⟨S,x,y,pos,fun z => kap pos u lf z (nb z)⟩ ∧
    lsum S (fun z => kap pos u lf z (nb z)) ≤ 24 * Fb

def Test (m : Mesh) (mask : List Bool) (w score : Rat) : Prop :=
  ∃ g, AtCut m mask w g ∧ g.part g.S = score

theorem reject {m : Mesh} {mask : List Bool} {w score : Rat} (hw : 0 < w)
    (test : Test m mask w score) (negative : score < -w/64) :
    check m mask = false := by
  obtain ⟨g,obs,total⟩ := test
  obtain ⟨X,L,U,t,B,Fb,p,u,lf,S,nb,x,y,lam,sl,sr,unf,err,tiny,fb,gap,
    nd,ns,cyc,sym,hx,hy,xy,glue,compat,nonzero,len,fl,fr,ne,pl,pr,la,lb,ra,rb,
    ua,ub,va,vb,l0,l1,lmax,ol,orr,l₂,l₃,r₂,r₃,shape,cap⟩ := obs
  subst g
  have eq : qS p u lf nb S (sub (p y) (p x)) (p x) = score :=
    (as_sum _ _).trans total
  let C := CornerBounds.loss t B
  exact check_false_of_cutDataT m mask
    ⟨X,L,U,4,C,C,⟨unf,CornerBounds.uniform err tiny⟩,w/64,Fb,p,u,lf,S,nb,x,y,lam,sl,sr,
      by grind only,fb,gap,nd,ns,cyc,sym,hx,hy,xy,glue,compat,nonzero,len,fl,fr,ne,pl,pr,
      la,lb,ra,rb,ua,ub,va,vb,l0,l1,lmax,by decide,ol,orr,l₂,l₃,r₂,r₃,
      by rw [eq]; grind only,cap⟩

theorem overlap {m : Mesh} {mask : List Bool} {w score : Rat} (hw : 0 < w)
    (mesh : MeshValid m) (route : RouteValid m mask (traversal m mask))
    (test : Test m mask w score) (negative : score < -w/64) : Overlaps m mask := by
  have no := reject hw test negative
  intro q glued metric
  apply Classical.byContradiction
  intro clean
  have ok := (check_correct (K := Rat) m mask).mpr
    ⟨mesh,route,q,glued,metric,fun i j hi hj ne p ip => clean ⟨i,j,hi,hj,ne,p,ip⟩⟩
  exact Bool.noConfusion (ok.symm.trans no)

end Bridge.RootCut
