module

public import ConvexUnfolding.Nets.Exterior.CrossAssembly

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Algebraic cores of ALL_MASK_BIJECTION Lemmas 6.1–6.2 on X's first-order field

Module `ConvexUnfolding.Nets.Heights.Transition`, namespace `ConvexUnfolding.SectionI.HGT`.
All vector operations are X's (`Ext.add2`, `sub2`, `scale2`, `dot2`, `det2`, `J2`).

Proved (no hypotheses beyond those displayed):

* `gradient_dot`: X's `gradient P H f` interpolates the heights on the face: for a
  nondegenerate face (`det ≠ 0`) and any two of its corners `i, j`,
  `g·(P j − P i) = H j − H i` (Python `gradient`).
* `hinge_compatible`: two nondegenerate faces sharing the corners `a, b` have gradients with the
  same component along `b − a`: `(g_f − g_g)·(b − a) = 0`.
* `det_J_identity`: the planar identity `det(u,d)·J e = (u·e) d − (d·e) u`.
* `transition_rotation` (**formula (6.1)**): if `(g_f − g_g)·e = 0`, `e = b − a`, then
  `(S_f − S_g)(b) − (S_f − S_g)(a) = (−det(g_f, g_g)/2) · J e`, i.e. the transition
  `T_{f→g}` is a Killing field with rotation `ω(T_{f→g}) = −det(g_f, g_g)/2`.
* `hinge_update` (**X's `propStep` solves (N1)**): the update computed by X's
  `propagate_component` step across a hinge `(a, b)` (exactly the `want`/`om2`/`tr2` lines of
  `Ext.propStep`) gives a field on `g` that agrees with the field of `f` at `a`, and, when the
  gradients are compatible and `a ≠ b`, also at `b`, with rotation
  `om2 = om_f − det(g_f, g_g)/2`.
* `holonomy_rotation` (**formula (6.2), algebraic core**): a sum of Killing fields that vanishes
  at `z` is the rotation `(Σ ω_i) J (p − z)`; with `holonomy_vanishes`, the telescoping of the
  transition values at a vertex `z` around a closed star.
* `stellar_curvature` (**Lemma 6.2(1), algebraic core**): replacing a gradient `g` by
  `g + R u_i` on the three faces of a subdivision gives
  `½ Σ det(g + R u_i, g + R u_{i+1}) = R² · ½ Σ det(u_i, u_{i+1})` (no linear term in `R`).

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.HGT

open ConvexUnfolding.SectionI.Ext (Q2 add2 sub2 scale2 dot2 det2 J2 gradient)

/-! ## 0. Definitional unfoldings of X's vector operations (by `rfl`; no equation lemma of X's
definitions is generated in this module) -/

theorem add2_def (a b : Q2) : add2 a b=(a.1+b.1, a.2+b.2) := rfl
theorem sub2_def (a b : Q2) : sub2 a b=(a.1-b.1, a.2-b.2) := rfl
theorem scale2_def (c : Rat) (a : Q2) : scale2 c a=(c*a.1, c*a.2) := rfl
theorem dot2_def (a b : Q2) : dot2 a b=a.1*b.1+a.2*b.2 := rfl
theorem det2_def (a b : Q2) : det2 a b=a.1*b.2-a.2*b.1 := rfl
theorem J2_def (a : Q2) : J2 a=(-a.2, a.1) := rfl

/-! ## 1. Gradients interpolate heights -/

theorem gradient_dot (P : Nat → Q2) (H : Nat → Rat) (f : Nat × Nat × Nat)
    (hd : det2 (sub2 (P f.2.1) (P f.1)) (sub2 (P f.2.2) (P f.1))≠0) :
    dot2 (gradient P H f) (sub2 (P f.2.1) (P f.1))=H f.2.1-H f.1 ∧
    dot2 (gradient P H f) (sub2 (P f.2.2) (P f.1))=H f.2.2-H f.1 := by
  unfold gradient
  generalize hu : sub2 (P f.2.1) (P f.1) = u at hd ⊢
  generalize hv : sub2 (P f.2.2) (P f.1) = v at hd ⊢
  generalize hx : H f.2.1-H f.1 = x
  generalize hy : H f.2.2-H f.1 = y
  obtain ⟨u1,u2⟩ := u
  obtain ⟨v1,v2⟩ := v
  simp only [dot2_def,det2_def] at hd ⊢
  generalize hD : u1*v2-u2*v1 = D at hd ⊢
  have hinv : D*D⁻¹=1 := Rat.mul_inv_cancel _ hd
  simp only [Rat.div_def]
  constructor
  · have : (x*v2-y*u2)*D⁻¹*u1+(u1*y-v1*x)*D⁻¹*u2=x*(u1*v2-u2*v1)*D⁻¹ := by grind
    rw [this,hD,Rat.mul_assoc,hinv,Rat.mul_one]
  · have : (x*v2-y*u2)*D⁻¹*v1+(u1*y-v1*x)*D⁻¹*v2=y*(u1*v2-u2*v1)*D⁻¹ := by grind
    rw [this,hD,Rat.mul_assoc,hinv,Rat.mul_one]

/-- The three corners of a face as a function of the index `0, 1, 2`. -/
def corner (f : Nat × Nat × Nat) (i : Nat) : Nat := if i=0 then f.1 else if i=1 then f.2.1 else f.2.2

/-- For any two corners `i, j ∈ {0,1,2}` of a nondegenerate face, `g·(P j − P i) = H j − H i`. -/
theorem gradient_dot_corners (P : Nat → Q2) (H : Nat → Rat) (f : Nat × Nat × Nat)
    (hd : det2 (sub2 (P f.2.1) (P f.1)) (sub2 (P f.2.2) (P f.1))≠0) (i j : Nat) (hi : i<3) (hj : j<3) :
    dot2 (gradient P H f) (sub2 (P (corner f j)) (P (corner f i)))=H (corner f j)-H (corner f i) := by
  obtain ⟨h1,h2⟩ := gradient_dot P H f hd
  generalize gradient P H f = g at h1 h2 ⊢
  have key : ∀ k, k<3 → dot2 g (sub2 (P (corner f k)) (P f.1))=H (corner f k)-H f.1 := by
    intro k hk
    unfold corner
    by_cases k0 : k=0
    · simp only [k0,↓reduceIte]; obtain ⟨a,b⟩ := P f.1; simp only [sub2_def,dot2_def]; grind
    · by_cases k1 : k=1
      · simp only [k1,↓reduceIte,Nat.one_ne_zero]; exact h1
      · simp only [k0,k1,↓reduceIte]; exact h2
  have ei := key i hi
  have ej := key j hj
  revert ei ej
  generalize P (corner f i) = pi
  generalize P (corner f j) = pj
  generalize P f.1 = p0
  obtain ⟨a,b⟩ := pi; obtain ⟨c,d⟩ := pj; obtain ⟨e1,e2⟩ := p0; obtain ⟨g1,g2⟩ := g
  simp only [sub2_def,dot2_def]
  intro ei ej
  grind

/-- **Hinge compatibility**: two nondegenerate faces with corners `a = corner f i = corner g i'`
and `b = corner f j = corner g j'` have `(g_f − g_g)·(P b − P a) = 0`. -/
theorem hinge_compatible (P : Nat → Q2) (H : Nat → Rat) (f g : Nat × Nat × Nat)
    (hf : det2 (sub2 (P f.2.1) (P f.1)) (sub2 (P f.2.2) (P f.1))≠0)
    (hg : det2 (sub2 (P g.2.1) (P g.1)) (sub2 (P g.2.2) (P g.1))≠0)
    (i j i' j' : Nat) (hi : i<3) (hj : j<3) (hi' : i'<3) (hj' : j'<3)
    (ha : corner f i=corner g i') (hb : corner f j=corner g j') :
    dot2 (sub2 (gradient P H f) (gradient P H g)) (sub2 (P (corner f j)) (P (corner f i)))=0 := by
  have e1 := gradient_dot_corners P H f hf i j hi hj
  have e2 := gradient_dot_corners P H g hg i' j' hi' hj'
  rw [← ha,← hb] at e2
  revert e1 e2
  generalize gradient P H f = u
  generalize gradient P H g = w
  generalize P (corner f j) = pb
  generalize P (corner f i) = pa
  obtain ⟨u1,u2⟩ := u; obtain ⟨w1,w2⟩ := w; obtain ⟨a1,a2⟩ := pa; obtain ⟨b1,b2⟩ := pb
  simp only [sub2_def,dot2_def]
  intro e1 e2
  grind

/-! ## 2. Strains, Killing fields, transitions -/

/-- Python `LightCap.S(f, p) = (g·p/2) g` (X's `capS`, for the gradient `g`). -/
def strain (g p : Q2) : Q2 := scale2 (dot2 g p/2) g

/-- The Killing field `p ↦ τ + ω J p` (X's field part of `fieldAt`). -/
def killing (om : Rat) (tr p : Q2) : Q2 := add2 tr (scale2 om (J2 p))

theorem det_J_identity (u d e : Q2) :
    scale2 (det2 u d) (J2 e)=sub2 (scale2 (dot2 u e) d) (scale2 (dot2 d e) u) := by
  obtain ⟨u1,u2⟩ := u; obtain ⟨d1,d2⟩ := d; obtain ⟨e1,e2⟩ := e
  simp only [scale2_def,det2_def,J2_def,sub2_def,dot2_def,Prod.mk.injEq]
  constructor <;> grind

theorem strain_sub (g a b : Q2) : sub2 (strain g b) (strain g a)=strain g (sub2 b a) := by
  obtain ⟨g1,g2⟩ := g; obtain ⟨a1,a2⟩ := a; obtain ⟨b1,b2⟩ := b
  simp only [strain,scale2_def,dot2_def,sub2_def,Prod.mk.injEq]
  constructor <;> grind

/-- The strain difference along `e` when `(g_f − g_g)·e = 0`. -/
theorem strain_diff (gf gg e : Q2) (hc : dot2 (sub2 gf gg) e=0) :
    sub2 (strain gf e) (strain gg e)=scale2 (-(det2 gf gg)/2) (J2 e) := by
  revert hc
  obtain ⟨g1,g2⟩ := gf; obtain ⟨h1,h2⟩ := gg; obtain ⟨e1,e2⟩ := e
  simp only [strain,scale2_def,dot2_def,sub2_def,det2_def,J2_def,Prod.mk.injEq]
  intro hc
  constructor
  · have : (g1*e1+g2*e2)/2*g1-(h1*e1+h2*e2)/2*h1-(-(g1*h2-g2*h1)/2*-e2)=
        (g1+h1)/2*((g1-h1)*e1+(g2-h2)*e2) := by grind
    rw [hc,Rat.mul_zero] at this; grind
  · have : (g1*e1+g2*e2)/2*g2-(h1*e1+h2*e2)/2*h2-(-(g1*h2-g2*h1)/2*e1)=
        (g2+h2)/2*((g1-h1)*e1+(g2-h2)*e2) := by grind
    rw [hc,Rat.mul_zero] at this; grind

/-- **Formula (6.1).** If `(g_f − g_g)·(b − a) = 0` then
`(S_f − S_g)(b) − (S_f − S_g)(a) = (−det(g_f, g_g)/2)·J(b − a)`. -/
theorem transition_rotation (gf gg a b : Q2) (hc : dot2 (sub2 gf gg) (sub2 b a)=0) :
    sub2 (sub2 (strain gf b) (strain gg b)) (sub2 (strain gf a) (strain gg a))=
      scale2 (-(det2 gf gg)/2) (J2 (sub2 b a)) := by
  rw [← strain_diff gf gg (sub2 b a) hc,← strain_sub gf a b,← strain_sub gg a b]
  obtain ⟨x1,x2⟩ := strain gf b; obtain ⟨y1,y2⟩ := strain gg b
  obtain ⟨z1,z2⟩ := strain gf a; obtain ⟨w1,w2⟩ := strain gg a
  simp only [sub2_def,Prod.mk.injEq]; constructor <;> grind

/-! ## 3. X's `propStep` hinge update solves (N1) -/

/-- **X's hinge update** (the `want`/`om2`/`tr2` lines of `Ext.propStep`, with `capS` written as
`strain` of the face gradients): the new field on `g` agrees with the field of `f` at `pa`;
if `(g_f − g_g)·(pb − pa) = 0` and `|pb − pa|² ≠ 0`, it agrees at `pb` too, and its rotation is
`om − det(g_f, g_g)/2`. -/
theorem hinge_update (gf gg : Q2) (om : Rat) (tr pa pb : Q2) :
    let uf := fun p => add2 (strain gf p) (killing om tr p)
    let ed := sub2 pb pa
    let want := sub2 (sub2 (uf pb) (uf pa)) (strain gg ed)
    let om2 := dot2 want (J2 ed)/dot2 ed ed
    let tr2 := sub2 (sub2 (uf pa) (strain gg pa)) (scale2 om2 (J2 pa))
    let ug := fun p => add2 (strain gg p) (killing om2 tr2 p)
    ug pa=uf pa ∧ (dot2 (sub2 gf gg) ed=0 → dot2 ed ed≠0 → ug pb=uf pb ∧ om2=om-det2 gf gg/2) := by
  intro uf ed want om2 tr2 ug
  constructor
  · show add2 (strain gg pa) (killing om2 tr2 pa)=uf pa
    simp only [killing,tr2]
    obtain ⟨a1,a2⟩ := strain gg pa; obtain ⟨u1,u2⟩ := uf pa; obtain ⟨j1,j2⟩ := J2 pa
    simp only [add2_def,sub2_def,scale2_def,Prod.mk.injEq]; constructor <;> grind
  · intro hc hD
    -- want = λ J ed with λ = om − det/2
    have hk : sub2 (killing om tr pb) (killing om tr pa)=scale2 om (J2 ed) := by
      simp only [killing,ed]
      obtain ⟨t1,t2⟩ := tr; obtain ⟨a1,a2⟩ := pa; obtain ⟨b1,b2⟩ := pb
      simp only [add2_def,sub2_def,scale2_def,J2_def,Prod.mk.injEq]; constructor <;> grind
    have hs := strain_diff gf gg ed hc
    have hsf := strain_sub gf pa pb
    have hwant : want=scale2 (om-det2 gf gg/2) (J2 ed) := by
      simp only [want,uf]
      revert hk hs hsf
      generalize killing om tr pb = kb
      generalize killing om tr pa = ka
      generalize strain gf pb = sb
      generalize strain gf pa = sa
      generalize strain gf ed = se
      generalize strain gg ed = te
      generalize J2 ed = je
      obtain ⟨kb1,kb2⟩ := kb; obtain ⟨ka1,ka2⟩ := ka; obtain ⟨sb1,sb2⟩ := sb; obtain ⟨sa1,sa2⟩ := sa
      obtain ⟨se1,se2⟩ := se; obtain ⟨te1,te2⟩ := te; obtain ⟨je1,je2⟩ := je
      simp only [add2_def,sub2_def,scale2_def,Prod.mk.injEq]
      intro hk hs hsf
      constructor <;> grind
    have hJ : dot2 (J2 ed) (J2 ed)=dot2 ed ed := by
      obtain ⟨e1,e2⟩ := ed; simp only [dot2_def,J2_def]; grind
    have hom2 : om2=om-det2 gf gg/2 := by
      show dot2 want (J2 ed)/dot2 ed ed=_
      rw [hwant]
      have : dot2 (scale2 (om-det2 gf gg/2) (J2 ed)) (J2 ed)=(om-det2 gf gg/2)*dot2 (J2 ed) (J2 ed) := by
        obtain ⟨j1,j2⟩ := J2 ed; simp only [dot2_def,scale2_def]; grind
      rw [this,hJ,Rat.div_def,Rat.mul_assoc,Rat.mul_inv_cancel _ hD,Rat.mul_one]
    refine ⟨?_,hom2⟩
    -- ug pb = uf pa + S_g(ed) + om2 J ed = uf pa + want + S_g(ed) = uf pb
    have hsg := strain_sub gg pa pb
    show add2 (strain gg pb) (killing om2 tr2 pb)=uf pb
    have hw2 : scale2 om2 (J2 ed)=want := by rw [hom2,hwant]
    have hjd : J2 ed=sub2 (J2 pb) (J2 pa) := by
      simp only [ed]; obtain ⟨a1,a2⟩ := pa; obtain ⟨b1,b2⟩ := pb
      simp only [J2_def,sub2_def,Prod.mk.injEq]; constructor <;> grind
    simp only [killing,tr2]
    simp only [want] at hw2
    rw [hjd] at hw2
    revert hw2 hsg
    generalize uf pb = ub
    generalize uf pa = ua
    generalize strain gg pb = gb
    generalize strain gg pa = ga
    generalize strain gg ed = ge
    generalize J2 pb = jb
    generalize J2 pa = ja
    obtain ⟨ub1,ub2⟩ := ub; obtain ⟨ua1,ua2⟩ := ua; obtain ⟨gb1,gb2⟩ := gb; obtain ⟨ga1,ga2⟩ := ga
    obtain ⟨ge1,ge2⟩ := ge; obtain ⟨jb1,jb2⟩ := jb; obtain ⟨ja1,ja2⟩ := ja
    simp only [add2_def,sub2_def,scale2_def,Prod.mk.injEq]
    intro hw2 hsg
    constructor <;> grind

/-! ## 4. Holonomy (formula (6.2), algebraic core) -/

/-- Sum of Killing fields `(ω_i, τ_i)` evaluated at `p`. -/
def ksum (l : List (Rat × Q2)) (p : Q2) : Q2 := l.foldr (fun k acc => add2 (killing k.1 k.2 p) acc) (0,0)
/-- Total rotation `Σ ω_i`. -/
def omsum (l : List (Rat × Q2)) : Rat := l.foldr (fun k acc => k.1+acc) 0

theorem ksum_split (l : List (Rat × Q2)) (p : Q2) :
    ksum l p=add2 (ksum l (0,0)) (scale2 (omsum l) (J2 p)) := by
  induction l with
  | nil => simp only [ksum,omsum,List.foldr_nil,add2_def,scale2_def,J2_def,Prod.mk.injEq]; constructor <;> grind
  | cons k l ih =>
    simp only [ksum,omsum,List.foldr_cons] at ih ⊢
    rw [ih]
    generalize l.foldr (fun k acc => add2 (killing k.1 k.2 (0,0)) acc) (0,0) = a
    generalize l.foldr (fun k acc => k.1+acc) 0 = w
    obtain ⟨o,t1,t2⟩ := k; obtain ⟨a1,a2⟩ := a; obtain ⟨p1,p2⟩ := p
    simp only [killing,add2_def,scale2_def,J2_def,Prod.mk.injEq]; constructor <;> grind

/-- **Holonomy is a rotation about `z`**: if the Killing fields sum to zero at `z`, their sum is
`(Σ ω_i)·J(p − z)`. -/
theorem holonomy_rotation (l : List (Rat × Q2)) (z : Q2) (hz : ksum l z=(0,0)) (p : Q2) :
    ksum l p=scale2 (omsum l) (J2 (sub2 p z)) := by
  have h1 := ksum_split l p
  have h2 := ksum_split l z
  rw [hz] at h2
  rw [h1]
  revert h2
  generalize ksum l (0,0) = a
  generalize omsum l = w
  obtain ⟨a1,a2⟩ := a; obtain ⟨p1,p2⟩ := p; obtain ⟨z1,z2⟩ := z
  simp only [add2_def,scale2_def,J2_def,sub2_def,Prod.mk.injEq]
  intro h2
  constructor <;> grind

/-- Sum of a list of vectors. -/
def vsum (l : List Q2) : Q2 := l.foldr add2 (0,0)

theorem vsum_append (a b : List Q2) : vsum (a++b)=add2 (vsum a) (vsum b) := by
  induction a with
  | nil =>
    simp only [vsum,List.nil_append,List.foldr_nil]
    generalize List.foldr add2 (0,0) b = t
    obtain ⟨t1,t2⟩ := t
    simp only [add2_def,Prod.mk.injEq]; constructor <;> grind
  | cons x a ih =>
    simp only [vsum,List.cons_append,List.foldr_cons] at ih ⊢
    rw [ih]
    generalize a.foldr add2 (0,0) = s; generalize b.foldr add2 (0,0) = t
    obtain ⟨x1,x2⟩ := x; obtain ⟨s1,s2⟩ := s; obtain ⟨t1,t2⟩ := t
    simp only [add2_def,Prod.mk.injEq]; constructor <;> grind

theorem vsum_zipWith_sub (l m : List Q2) (h : l.length=m.length) :
    vsum (List.zipWith sub2 l m)=sub2 (vsum l) (vsum m) := by
  induction l generalizing m with
  | nil => cases m with
    | nil => simp only [vsum,List.zipWith_nil_left,List.foldr_nil,sub2_def,Prod.mk.injEq]; constructor <;> grind
    | cons _ _ => simp at h
  | cons x l ih =>
    cases m with
    | nil => simp at h
    | cons y m =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at h
      simp only [List.zipWith_cons_cons,vsum,List.foldr_cons] at ih ⊢
      rw [ih m h]
      generalize l.foldr add2 (0,0) = s; generalize m.foldr add2 (0,0) = t
      obtain ⟨x1,x2⟩ := x; obtain ⟨y1,y2⟩ := y; obtain ⟨s1,s2⟩ := s; obtain ⟨t1,t2⟩ := t
      simp only [add2_def,sub2_def,Prod.mk.injEq]; constructor <;> grind

/-- **Telescoping around a closed star**: for the strains `v_i = S_{f_i}(z)` of the faces
`f_0, …, f_{d-1}` around `z` (cyclically), the transition values at `z`,
`T_{f_i→f_{i+1}}(z) = v_i − v_{i+1}`, sum to zero. -/
theorem holonomy_vanishes (a : Q2) (rest : List Q2) :
    vsum (List.zipWith sub2 (a::rest) (rest++[a]))=(0,0) := by
  rw [vsum_zipWith_sub _ _ (by simp),vsum_append]
  simp only [vsum,List.foldr_cons,List.foldr_nil]
  generalize rest.foldr add2 (0,0) = s
  obtain ⟨a1,a2⟩ := a; obtain ⟨s1,s2⟩ := s
  simp only [add2_def,sub2_def,Prod.mk.injEq]; constructor <;> grind

/-! ## 5. Stellar transfer (Lemma 6.2(1), algebraic core) -/

/-- **No linear term in `R`**: `½ Σ det(g + R u_i, g + R u_{i+1}) = R²·½ Σ det(u_i, u_{i+1})`
over the three faces of a stellar subdivision. -/
theorem stellar_curvature (g u0 u1 u2 : Q2) (R : Rat) :
    (det2 (add2 g (scale2 R u0)) (add2 g (scale2 R u1))+det2 (add2 g (scale2 R u1)) (add2 g (scale2 R u2))+
      det2 (add2 g (scale2 R u2)) (add2 g (scale2 R u0)))/2=
    R*R*((det2 u0 u1+det2 u1 u2+det2 u2 u0)/2) := by
  obtain ⟨g1,g2⟩ := g; obtain ⟨a1,a2⟩ := u0; obtain ⟨b1,b2⟩ := u1; obtain ⟨c1,c2⟩ := u2
  simp only [det2_def,add2_def,scale2_def]
  grind

/-! ## 6. Bridge to X's field (definitional) -/

/-- X's `capS` is the strain of X's layout gradient `capG` (by `rfl`). -/
theorem capS_eq_strain (P : Nat → Q2) (Hh : Nat → Rat) (N : Nat) (L : Ext.LayoutState) (q : Nat) (p : Q2) :
    Ext.capS P Hh N L q p=strain (Ext.capG P Hh N L q) p := rfl

/-- X's `fieldAt` is strain plus Killing field (by `rfl`), so `hinge_update` applies verbatim to
the update lines of X's `propStep` with `gf = capG f`, `gg = capG g`. -/
theorem fieldAt_eq (P : Nat → Q2) (Hh : Nat → Rat) (N : Nat) (L : Ext.LayoutState) (q : Nat)
    (fld : Rat × Q2) (p : Q2) :
    Ext.fieldAt P Hh N L q fld p=add2 (strain (Ext.capG P Hh N L q) p) (killing fld.1 fld.2 p) := rfl

/-- X's layout gradient is X's `gradient` on the layout points and heights (by `rfl`), so
`gradient_dot_corners` and `hinge_compatible` apply with `P := lP P N L`, `H := lH Hh N L`. -/
theorem capG_eq (P : Nat → Q2) (Hh : Nat → Rat) (N : Nat) (L : Ext.LayoutState) (q : Nat) :
    Ext.capG P Hh N L q=gradient (Ext.lP P N L) (Ext.lH Hh N L) (Ext.lface L q) := rfl

end ConvexUnfolding.SectionI.HGT
