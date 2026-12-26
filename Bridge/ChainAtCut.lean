import Bridge.ChainCluster

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Fib.Hol SectionI.Fib.CT
open SectionI.Fib.CP SectionC.DyadicBounds
open SingleCut RootCut

noncomputable section
set_option maxHeartbeats 600000
variable {ι : Type} {d : Problem ι} {m : Nat} {D : BinaryTarget.Data} {M : Mesh}
    {p q L : Nat} {mask : List Bool} {H : Nat → Rat}
    {X Lay : Nat → Triangle Rat} {V : Nat → Fin 3 → Point Rat} {s B : Rat}
    {external : Nat → List Nat} {fallback : Nat → Nat → Nat}
    {outer : List Nat} {c y a f : Nat}

structure CutSide (D : BinaryTarget.Data) (M : Mesh) (mask : List Bool)
    (Lay : Nat → Triangle Rat) (pos : Nat → Point Rat) (i x y a : Nat) (u : P3) : Prop where
  bound : i < trF M mask
  perm : Perm3 u
  first : labs D M mask i u.1 = x
  second : labs D M mask i u.2.1 = y
  start : corner (Lay i) u.1 = pos x
  finish : corner (Lay i) u.2.1 = pos y
  margin : radius a ≤ area (Lay i) u

theorem at_cut (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (route : RouteValid M mask (traversal M mask)) (fine : Precision d p q L)
    (locked : (frameOf reg).Locked mask)
    (frame : InFrame d D M mask p q H X Lay V s B)
    (rows : Padded.Labels d m) (test : Masks.Mask m → Bool)
    (hc : c = 0 ∨ c = 1 ∨ c = 2) (hy : y ∈ G4.candidates c)
    (small : s ≤ 1) (gap : 2*CornerBounds.loss s B < unit d/64)
    (prec : CornerBounds.loss s B < radius (fractionBits (Padded.count d) f + a))
    (rim : let t := table d H V external fallback
      Rim d (Holonomy.pos (points d p q H)) (vel D M mask t) (lf d D M mask t)
        (ns d p q t) outer c (fixed d y))
    (cut : let t := table d H V external fallback
      let ℓ := lf d D M mask t
      let P := Holonomy.pos (points d p q H)
      ℓ c (fixed d y) ≠ ℓ (fixed d y) c ∧
        ∃ u v, CutSide D M mask Lay P (ℓ c (fixed d y)) c (fixed d y) a u ∧
          CutSide D M mask Lay P (ℓ (fixed d y) c) (fixed d y) c a v)
    (cap : let t := table d H V external fallback
      let g := sample d D M mask p q t (outer ++ branch reg rows test mask c) c (fixed d y)
      lsum outer g.κ ≤ 23*power f) :
    AtCut M mask (unit d)
      (sample d D M mask p q (table d H V external fallback)
        (outer ++ branch reg rows test mask c) c (fixed d y)) := by
  let t := table d H V external fallback
  let S := outer ++ branch reg rows test mask c
  let ℓ := lf d D M mask t
  let u := vel D M mask t
  let nb := ns d p q t
  let P := Holonomy.pos (points d p q H)
  let lam := fraction (Padded.count d) f
  let left := ℓ c (fixed d y)
  let right := ℓ (fixed d y) c
  let g := sample d D M mask p q t S c (fixed d y)
  obtain ⟨simple,ordered,cycle,sym,root,off,adj,glue,internal⟩ :=
    cluster (external:=external) (fallback:=fallback) (outer:=outer) (y:=y) (c:=c)
      reg route fine locked frame rows test (by omega) rim
  obtain ⟨ne,l,r,lt,rt⟩ := cut
  obtain ⟨_,_,nz,len⟩ := projection d p q D M mask t H S hc hy
  obtain ⟨lp,lh,lb⟩ := fraction_spec fine.two f
  obtain ⟨l0,l1,l2⟩ := area_gap prec lh lt.margin
  obtain ⟨r0,r1,r2⟩ := area_gap prec lh rt.margin
  have first := lt.start.trans rt.finish.symm
  have last := lt.finish.trans rt.start.symm
  obtain ⟨a1,a2⟩ := sides Lay left right l r lt.perm rt.perm first last
    (a:=1-lam) (b:=lam) (by grind only) l2 l1
  obtain ⟨b1,b2⟩ := sides Lay right left r l rt.perm lt.perm last.symm first.symm
    (a:=lam) (b:=1-lam) (by grind only) r1 r2
  have read (i : Nat) (hi : i < trF M mask) (k : Fin 3) {z : Nat}
      (eq : labs D M mask i k = z) : V i k = u i z := by
    rw [← eq]
    exact (uOf_corner _ _ _ (distinct_corners reg.mesh route _ hi) _).symm
  refine ⟨X,Lay,V,s,B,power f,P,u,ℓ,S,nb,c,fixed d y,lam,l,r,frame.actual,frame.bound,
    small,power_one_le _,gap,simple,ordered,cycle,sym,root,off,adj,glue,internal,nz,len,
    lt.bound,rt.bound,ne,lt.perm,rt.perm,lt.start,lt.finish,rt.start,rt.finish,
    read _ lt.bound _ lt.first,read _ lt.bound _ lt.second,read _ rt.bound _ rt.first,
    read _ rt.bound _ rt.second,lp,Lean.Grind.Preorder.lt_of_le_of_lt lh (by decide +kernel),lb,
    area_developed frame.bound small lt.bound lt.perm l0,
    area_developed frame.bound small rt.bound rt.perm r0,
    a1,a2,b1,b2,rfl,?_⟩
  change lsum (outer ++ branch reg rows test mask c) g.κ ≤ 24*power f
  have src : lsum (branch reg rows test mask c) g.κ ≤ 3*radius 600 :=
    branch_cap reg route fine rows test (frame.strain external fallback) S c (fixed d y)
  change lsum outer g.κ ≤ 23*power f at cap
  have h : 3*radius 600 ≤ 1 := by decide +kernel
  have := power_one_le f
  rw [lsum_append]
  grind only

end
end Bridge.Chain.Cuts
