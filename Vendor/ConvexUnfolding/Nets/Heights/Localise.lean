module

public import ConvexUnfolding.Nets.Heights.LocaliseChecks
public import ConvexUnfolding.Nets.Heights.Retained

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Curvature localisation of the relief responses (AMB Corollary 6.3(a) on the upper stars)

Module `ConvexUnfolding.Nets.Heights.Localise`,
namespace `ConvexUnfolding.SectionI.Ext`. **Stable names for FIB4a:** `ustar`, `starVerts`,
`curvSym_base_zero`, `curvSym_cross_zero`, `starCurv_ustar`, `reliefResponse_flat`,
`starCurv_resp_local`, `reliefResponse_off`, `curvSym_resp_off`, `curvSym_region`.

Throughout, `P : Nat → Q2` is any point map with `P v = fpPt v` for every label `v < 285` (this
holds for the layout points of every decoded state under `FootprintAt`, since `sourceShift N v = v`
for `v < 285`, and the upper faces are laid out unreflected, `upper_face_layout`).

Proved (no hypotheses beyond those displayed):

* **General star lemma `curvSym_region`.** If `K` vanishes off a label set `sp`, `H` is affine (in
  the points `P`) on a label set `S`, every face of `star` is nondegenerate, and every cyclic pair of
  faces passes the finite pair test `pairM S sp` in both orders, then `curvSym P star H K = 0`.
  (Proof: subtract the affine function; on each consecutive pair either a factor gradient vanishes
  or both gradients are orthogonal to the same shared edge.) Also `curvSym_resp_off`: a star that
  misses the support of `r_j` sees no `r_j` at all.
* **Birth facts.** `birth_affine` (an affine function interpolated at a birth stays affine, from
  the kernel-checked barycentric identity `fpPt z_k = Σ βi fpPt pi`, `Σ βi = 1`), `chain_affine`,
  **`regionM_affine`**: `heightsAt Hh R` is affine on the birth region `regM j` whenever `R k = 0`
  for all `k ≥ j`; `subM_affine` (the same on the three sub-regions, for `R k = 0`, `k > j`);
  **`reliefResponse_off`**: `r_j = reliefResponse j` vanishes off the mask `spM j`.
* **The upper stars** `ustar z` (`z ∈ starVerts`, the 155 interior upper-footprint vertices whose
  star meets a birth region): `ustar_nondeg`; certification `ustar_upper` (every face is an upper
  footprint face containing `z`), `ustar_complete` (every upper face containing `z` is in the star),
  `ustar_ccw` (consecutive faces are counterclockwise neighbours around `z`).
* **AMB Lemma 6.2(2),(3) on the upper stars:** **`curvSym_base_zero`**
  (`curvSym P (ustar z) (heightsAt Hh 0) r_j = 0`, every base heights `Hh`) and
  **`curvSym_cross_zero`** (`curvSym P (ustar z) r_i r_j = 0`, `i ≠ j`); hence
  **`starCurv_ustar`** (Corollary 6.3(a), unconditional on these stars):
  `κ_z(heightsAt Hh R) = κ_z(heightsAt Hh 0) + Σ_{j<136} R_j² · κ_z(r_j)`.
* **Localisation:** **`reliefResponse_flat`**: if `z` is neither `z_j` nor a parent of birth `j`
  (`bsk j`, equal to the labels of `activeBirths[j]` by `bsk_eq`), then `r_j` is flat on `ustar z`;
  so **`starCurv_resp_local`**: `κ_z(r_j) = 0`, i.e. `a_{z,j} = 0` unless `z ∈ {z_j} ∪ parents(j)`.

Remark (stated, found this round): flatness alone does **not** give the cross terms. At a vertex
that is a parent of two births (or the vertex of one and a parent of another), both responses are
non-flat; the cross term still vanishes, by the pair test (transversality at the region boundary).

Not covered: the eight boundary vertices `0,1,2,3,4,5,6,8` of the upper disk (their layout stars
continue into reflected lower faces; three of them, `3,4,5`, are parents of births), and vertices
whose stars miss every birth region (there `r_j = 0` on the whole star, `curvSym_resp_off`).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

/-! ## 1. Masks -/

theorem inM_or (a b v : Nat) : inM (a ||| b) v=(inM a v || inM b v) := Nat.testBit_or a b v

theorem inM_pow (n v : Nat) : inM (2^n) v=decide (n=v) := Nat.testBit_two_pow

theorem inM_fm (t : Nat × Nat × Nat) (v : Nat) : inM (fm t) v=true ↔ v=t.1 ∨ v=t.2.1 ∨ v=t.2.2 := by
  unfold fm
  rw [inM_or,inM_or,inM_pow,inM_pow,inM_pow]
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  constructor <;> intro h <;> omega

theorem inM_and (a b v : Nat) : inM (a &&& b) v=(inM a v && inM b v) := Nat.testBit_and a b v

theorem mask_sub (a S c : Nat) (e : a &&& S=a) (hc : inM a c=true) : inM S c=true := by
  have := inM_and a S c
  rw [e,hc] at this
  cases h : inM S c
  · rw [h] at this; exact absurd this (by decide)
  · rfl

theorem mask_off (a S c : Nat) (e : a &&& S=0) (hc : inM a c=true) : inM S c=false := by
  have := inM_and a S c
  rw [e,hc] at this
  have h0 : inM 0 c=false := Nat.zero_testBit c
  rw [h0] at this
  cases h : inM S c
  · rfl
  · rw [h] at this; exact absurd this (by decide)

theorem allInM_spec (t : Nat × Nat × Nat) (S : Nat) (h : allInM t S=true) (v : Nat)
    (hv : v=t.1 ∨ v=t.2.1 ∨ v=t.2.2) : inM S v=true := by
  unfold allInM at h
  exact mask_sub _ S v (by simpa using h) ((inM_fm t v).mpr hv)

theorem noneInM_spec (t : Nat × Nat × Nat) (sp : Nat) (h : noneInM t sp=true) (v : Nat)
    (hv : v=t.1 ∨ v=t.2.1 ∨ v=t.2.2) : inM sp v=false := by
  unfold noneInM at h
  exact mask_off _ sp v (by simpa using h) ((inM_fm t v).mpr hv)

/-! ## 2. Gradients of affine and of vanishing data -/

/-- A nondegenerate face for the points `P`. -/
def Nondeg (P : Nat → Q2) (f : Nat × Nat × Nat) : Prop :=
  det2 (sub2 (P f.2.1) (P f.1)) (sub2 (P f.2.2) (P f.1))≠0

/-- `H` agrees with an affine function of the points on the label mask `S`. -/
def AffineOn (P : Nat → Q2) (H : Nat → Rat) (S : Nat) : Prop :=
  ∃ α g, ∀ v, inM S v=true → H v=α+dot2 g (P v)

theorem det2_swap (a b : Q2) : det2 a b=-det2 b a := by rw [det2_def,det2_def]; grind

theorem mul_cancel_r (x y : Rat) (hy : y≠0) (h : x*y=0) : x=0 := by
  have : x=x*y*y⁻¹ := by rw [Rat.mul_assoc,Rat.mul_inv_cancel _ hy,Rat.mul_one]
  rw [this,h,Rat.zero_mul]

theorem vec_zero_of_dots (w u v : Q2) (hd : det2 u v≠0) (hu : dot2 w u=0) (hv : dot2 w v=0) : w=(0,0) := by
  obtain ⟨w1,w2⟩ := w
  obtain ⟨u1,u2⟩ := u
  obtain ⟨v1,v2⟩ := v
  simp only [dot2_def,det2_def] at hd hu hv
  have h1 : w1*(u1*v2-u2*v1)=0 := by
    rw [show w1*(u1*v2-u2*v1)=(w1*u1+w2*u2)*v2-(w1*v1+w2*v2)*u2 by grind,hu,hv]; grind
  have h2 : w2*(u1*v2-u2*v1)=0 := by
    rw [show w2*(u1*v2-u2*v1)=(w1*v1+w2*v2)*u1-(w1*u1+w2*u2)*v1 by grind,hu,hv]; grind
  rw [mul_cancel_r _ _ hd h1,mul_cancel_r _ _ hd h2]

theorem dot2_sub_lin (G g a b : Q2) : dot2 (sub2 G g) (sub2 b a)=dot2 G (sub2 b a)-(dot2 g b-dot2 g a) := by
  obtain ⟨G1,G2⟩ := G
  obtain ⟨g1,g2⟩ := g
  obtain ⟨a1,a2⟩ := a
  obtain ⟨b1,b2⟩ := b
  simp only [sub2_def,dot2_def]; grind

/-- On a nondegenerate face, the gradient of affine data `α + g·P` is `g`. -/
theorem gradient_affine (P : Nat → Q2) (H : Nat → Rat) (f : Nat × Nat × Nat) (hd : Nondeg P f) (α : Rat) (g : Q2)
    (h0 : H f.1=α+dot2 g (P f.1)) (h1 : H f.2.1=α+dot2 g (P f.2.1)) (h2 : H f.2.2=α+dot2 g (P f.2.2)) :
    gradient P H f=g := by
  obtain ⟨e1,e2⟩ := gradient_dot P H f hd
  have k : sub2 (gradient P H f) g=(0,0) := by
    apply vec_zero_of_dots _ _ _ hd
    · rw [dot2_sub_lin,e1,h1,h0]; grind
    · rw [dot2_sub_lin,e2,h2,h0]; grind
  exact sub2_eq_zero _ _ k

theorem gradient_zero (P : Nat → Q2) (H : Nat → Rat) (f : Nat × Nat × Nat)
    (h0 : H f.1=0) (h1 : H f.2.1=0) (h2 : H f.2.2=0) : gradient P H f=(0,0) := by
  rw [gradient_def',h0,h1,h2,Prod.mk.injEq]
  constructor <;> rw [Rat.div_def] <;> grind

theorem det2_zero_left (v : Q2) : det2 (0,0) v=0 := by rw [det2_def]; grind
theorem det2_zero_right (v : Q2) : det2 v (0,0)=0 := by rw [det2_def]; grind

/-- Splitting off a height function `L` in the first slot of `curvSym`. -/
theorem curvSym_split (P : Nat → Q2) (star : List (Nat × Nat × Nat)) (H K L : Nat → Rat) :
    curvSym P star H K=curvSym P star (fun v => H v-L v) K+curvSym P star L K := by
  have e : H=fun v => (fun v => H v-L v) v+L v := by funext v; show H v=H v-L v+L v; grind
  conv => lhs; rw [e]
  unfold curvSym
  rw [curvB_addL,curvB_addR]
  grind

theorem det_zero_of_perp (u v d : Q2) (hu : dot2 u d=0) (hv : dot2 v d=0) (hd : dot2 d d≠0) : det2 u v=0 := by
  obtain ⟨u1,u2⟩ := u
  obtain ⟨v1,v2⟩ := v
  obtain ⟨d1,d2⟩ := d
  simp only [dot2_def,det2_def] at hu hv hd ⊢
  have : (u1*v2-u2*v1)*(d1*d1+d2*d2)=0 := by
    rw [show (u1*v2-u2*v1)*(d1*d1+d2*d2)=(u1*d1+u2*d2)*(v2*d1-v1*d2)-(v1*d1+v2*d2)*(u2*d1-u1*d2) by grind,hu,hv]
    grind
  exact mul_cancel_r _ _ hd this

theorem corner_of_fm (b : Nat × Nat × Nat) (x : Nat) (h : inM (fm b) x=true) : ∃ i, i<3 ∧ corner b i=x := by
  rcases (inM_fm b x).mp h with h|h|h
  · exact ⟨0,by decide,by rw [corner_at0]; exact h.symm⟩
  · exact ⟨1,by decide,by rw [corner_at1]; exact h.symm⟩
  · exact ⟨2,by decide,by rw [corner_at2]; exact h.symm⟩

/-! ## 3. The pair test and the general star lemma -/

theorem edge_det_zero (P : Nat → Q2) (H' K : Nat → Rat) (S sp : Nat) (a b : Nat × Nat × Nat)
    (hna : Nondeg P a) (hH : ∀ v, inM S v=true → H' v=0) (hK : ∀ v, inM sp v=false → K v=0)
    (i j : Nat) (hi : i<3) (hj : j<3) (h : edgeM S sp (corner a i) (corner a j) b=true)
    (hnb : Nondeg P b) : det2 (gradient P H' a) (gradient P K b)=0 := by
  unfold edgeM at h
  simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨hxy,hbx⟩,hby⟩,hSx⟩,hSy⟩,hpx⟩,hpy⟩ := h
  have hij : i≠j := by intro e; subst e; exact hxy rfl
  have ha := gradient_dot_corners P H' a hna i j hi hj
  rw [hH _ hSx,hH _ hSy] at ha
  obtain ⟨i',hi',ex⟩ := corner_of_fm b _ hbx
  obtain ⟨j',hj',ey⟩ := corner_of_fm b _ hby
  have hb := gradient_dot_corners P K b hnb i' j' hi' hj'
  rw [ex,ey,hK _ hpx,hK _ hpy] at hb
  exact det_zero_of_perp _ _ _ (by rw [ha]; grind) (by rw [hb]; grind) (corner_dot_ne P a hna i j hi hj hij)

theorem pair_det_zero (P : Nat → Q2) (H' K : Nat → Rat) (S sp : Nat) (a b : Nat × Nat × Nat)
    (hna : Nondeg P a) (hnb : Nondeg P b) (hH : ∀ v, inM S v=true → H' v=0) (hK : ∀ v, inM sp v=false → K v=0)
    (h : pairM S sp a b=true) : det2 (gradient P H' a) (gradient P K b)=0 := by
  unfold pairM at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((h|h)|h)|h)|h
  · rw [gradient_zero P K b (hK _ (noneInM_spec b sp h _ (Or.inl rfl)))
      (hK _ (noneInM_spec b sp h _ (Or.inr (Or.inl rfl)))) (hK _ (noneInM_spec b sp h _ (Or.inr (Or.inr rfl))))]
    exact det2_zero_right _
  · rw [gradient_zero P H' a (hH _ (allInM_spec a S h _ (Or.inl rfl)))
      (hH _ (allInM_spec a S h _ (Or.inr (Or.inl rfl)))) (hH _ (allInM_spec a S h _ (Or.inr (Or.inr rfl))))]
    exact det2_zero_left _
  · exact edge_det_zero P H' K S sp a b hna hH hK 0 1 (by decide) (by decide) h hnb
  · exact edge_det_zero P H' K S sp a b hna hH hK 0 2 (by decide) (by decide) h hnb
  · exact edge_det_zero P H' K S sp a b hna hH hK 1 2 (by decide) (by decide) h hnb

theorem qsum_zero_of {α : Type} (F : α → Rat) : ∀ l : List α, (∀ x, x∈l → F x=0) → qsum (l.map F)=0
  | [], _ => rfl
  | a::l, h => by
    rw [List.map_cons,qsum_cons',h a List.mem_cons_self,qsum_zero_of F l (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    grind

theorem mem_cycPairs {α : Type} (l : List α) (p : α × α) (hp : p∈cycPairs l) : p.1∈l ∧ p.2∈l :=
  ⟨(List.of_mem_zip hp).1,mem_rot1 l _ (List.of_mem_zip hp).2⟩

theorem curvB_zero_of (P : Nat → Q2) (star : List (Nat × Nat × Nat)) (A B : Nat → Rat)
    (h : ∀ p, p∈cycPairs star → det2 (gradient P A p.1) (gradient P B p.2)=0) : curvB P star A B=0 := by
  unfold curvB
  rw [qsum_zero_of (fun fg => det2 (gradient P A fg.1) (gradient P B fg.2)) (cycPairs star) h]
  grind

theorem curvSym_comm (P : Nat → Q2) (star : List (Nat × Nat × Nat)) (H K : Nat → Rat) :
    curvSym P star H K=curvSym P star K H := by
  unfold curvSym; grind

/-- **The general star lemma.** -/
theorem curvSym_region (P : Nat → Q2) (star : List (Nat × Nat × Nat)) (H K : Nat → Rat) (S sp : Nat)
    (hK : ∀ v, inM sp v=false → K v=0) (hH : AffineOn P H S) (hnd : ∀ f, f∈star → Nondeg P f)
    (hok : starM S sp star=true) : curvSym P star H K=0 := by
  obtain ⟨α,g,hag⟩ := hH
  have hH' : ∀ v, inM S v=true → H v-(α+dot2 g (P v))=0 := fun v hv => by rw [hag v hv]; grind
  have hL : curvSym P star (fun v => α+dot2 g (P v)) K=0 :=
    curvSym_flat P star _ K g (fun f hf => gradient_affine P _ f (hnd f hf) α g rfl rfl rfl)
  have hok' : ∀ p, p∈cycPairs star → pairM S sp p.1 p.2=true ∧ pairM S sp p.2 p.1=true := by
    intro p hp
    unfold starM at hok
    have := List.all_eq_true.mp hok p hp
    simpa only [Bool.and_eq_true] using this
  have key : ∀ H' : Nat → Rat, (∀ v, inM S v=true → H' v=0) → curvB P star H' K=0 ∧ curvB P star K H'=0 := by
    intro H' hH0
    constructor
    · apply curvB_zero_of
      intro p hp
      obtain ⟨m1,m2⟩ := mem_cycPairs star p hp
      exact pair_det_zero P H' K S sp p.1 p.2 (hnd _ m1) (hnd _ m2) hH0 hK (hok' p hp).1
    · apply curvB_zero_of
      intro p hp
      obtain ⟨m1,m2⟩ := mem_cycPairs star p hp
      rw [det2_swap,pair_det_zero P H' K S sp p.2 p.1 (hnd _ m2) (hnd _ m1) hH0 hK (hok' p hp).2]
      grind
  obtain ⟨h1,h2⟩ := key (fun v => H v-(α+dot2 g (P v))) hH'
  have hs := curvSym_split P star H K (fun v => α+dot2 g (P v))
  rw [hs,hL]
  unfold curvSym
  rw [h1,h2]
  grind

/-- A star missing the support of `K` sees nothing of `K` (no nondegeneracy needed). -/
theorem curvSym_off (P : Nat → Q2) (star : List (Nat × Nat × Nat)) (H K : Nat → Rat) (sp : Nat)
    (hK : ∀ v, inM sp v=false → K v=0) (hoff : ∀ f, f∈star → noneInM f sp=true) : curvSym P star H K=0 := by
  rw [curvSym_comm]
  exact curvSym_flat P star K H (0,0) (fun f hf => gradient_zero P K f
    (hK _ (noneInM_spec f sp (hoff f hf) _ (Or.inl rfl))) (hK _ (noneInM_spec f sp (hoff f hf) _ (Or.inr (Or.inl rfl))))
    (hK _ (noneInM_spec f sp (hoff f hf) _ (Or.inr (Or.inr rfl)))))

theorem flatOn_of_affine (P : Nat → Q2) (star : List (Nat × Nat × Nat)) (H : Nat → Rat) (S : Nat)
    (hnd : ∀ f, f∈star → Nondeg P f) (hsub : ∀ f, f∈star → allInM f S=true) (hH : AffineOn P H S) : FlatOn P star H := by
  obtain ⟨α,g,hag⟩ := hH
  exact ⟨g,fun f hf => gradient_affine P H f (hnd f hf) α g (hag _ (allInM_spec f S (hsub f hf) _ (Or.inl rfl)))
    (hag _ (allInM_spec f S (hsub f hf) _ (Or.inr (Or.inl rfl)))) (hag _ (allInM_spec f S (hsub f hf) _ (Or.inr (Or.inr rfl))))⟩

theorem flatOn_of_off (P : Nat → Q2) (star : List (Nat × Nat × Nat)) (K : Nat → Rat) (sp : Nat)
    (hK : ∀ v, inM sp v=false → K v=0) (hoff : ∀ f, f∈star → noneInM f sp=true) : FlatOn P star K :=
  ⟨(0,0),fun f hf => gradient_zero P K f
    (hK _ (noneInM_spec f sp (hoff f hf) _ (Or.inl rfl))) (hK _ (noneInM_spec f sp (hoff f hf) _ (Or.inr (Or.inl rfl))))
    (hK _ (noneInM_spec f sp (hoff f hf) _ (Or.inr (Or.inr rfl))))⟩

theorem starCurv_of_flat (P : Nat → Q2) (star : List (Nat × Nat × Nat)) (H : Nat → Rat) (h : FlatOn P star H) :
    starCurv P star H=0 := by
  obtain ⟨g,hg⟩ := h
  have := curvSym_flat P star H H g hg
  unfold curvSym at this; unfold starCurv; grind

/-! ## 4. Births: barycentric identity, affine chains, supports -/

theorem bsk_eq (k : Nat) (hk : k<activeBirths.length) : bsk k=skelOf activeBirths[k] := by
  unfold bsk
  rw [←skel_ok,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hk]; rfl

theorem fpPt_look (w : Nat) (hw : w<901) :
    fpPt w=(((fpLook w).1 : Rat)/(Cert.glob.dx : Rat), ((fpLook w).2 : Rat)/(Cert.glob.dx : Rat)) := by
  rw [fpLook_eq w (by have := vtab_length_ge; omega)]; rfl

theorem bary_at (k : Nat) (hk : k<activeBirths.length) : baryOK activeBirths[k]=true :=
  List.all_eq_true.mp bary_ok _ (List.getElem_mem hk)

/-- **An affine function interpolated at a birth stays affine** (relief `R k = 0`). -/
theorem birth_affine (P : Nat → Q2) (hP : ∀ v, v<285 → P v=fpPt v) (Hh R : Nat → Rat) (k : Nat)
    (hk : k<activeBirths.length) (hR : R k=0) (α : Rat) (g : Q2)
    (h0 : heightsAt Hh R activeBirths[k].2.1.1=α+dot2 g (P activeBirths[k].2.1.1))
    (h1 : heightsAt Hh R activeBirths[k].2.1.2.1=α+dot2 g (P activeBirths[k].2.1.2.1))
    (h2 : heightsAt Hh R activeBirths[k].2.1.2.2=α+dot2 g (P activeBirths[k].2.1.2.2)) :
    heightsAt Hh R activeBirths[k].1=α+dot2 g (P activeBirths[k].1) := by
  have hb := bary_at k hk
  unfold baryOK at hb
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨hs,hx⟩,hy⟩,hz⟩,hp0⟩,hp1⟩,hp2⟩ := hb
  rw [heightsAt_birth Hh R k hk,h0,h1,h2,hR,hP _ hz,hP _ hp0,hP _ hp1,hP _ hp2,
    fpPt_look _ (by omega),fpPt_look _ (by omega),fpPt_look _ (by omega),fpPt_look _ (by omega),←hx,←hy]
  generalize activeBirths[k].2.2.1=b0 at hs ⊢
  generalize activeBirths[k].2.2.2.1=b1 at hs ⊢
  generalize activeBirths[k].2.2.2.2=b2 at hs ⊢
  have e2 : b2=1-b0-b1 := by grind
  subst e2
  obtain ⟨g1,g2⟩ := g
  simp only [dot2_def,Rat.div_def]
  grind

theorem chainOK_cons' (lo acc k : Nat) (K : List Nat) : chainOK lo acc (k::K)=
    (decide (k<136) && decide (lo≤k) && inM acc (bsk k).2.1 && inM acc (bsk k).2.2.1 &&
      inM acc (bsk k).2.2.2 && chainOK lo (acc ||| 2^(bsk k).1) K) := rfl

theorem chainAcc_cons' (acc k : Nat) (K : List Nat) : chainAcc acc (k::K)=chainAcc (acc ||| 2^(bsk k).1) K := rfl

theorem suppChk_cons' (j sp n : Nat) (s : Skel) (l : List Skel) : suppChk j sp n (s::l)=
    ((inM sp s.1 || (n != j && !inM sp s.2.1 && !inM sp s.2.2.1 && !inM sp s.2.2.2)) && suppChk j sp (n+1) l) := rfl

theorem chain_affine (P : Nat → Q2) (hP : ∀ v, v<285 → P v=fpPt v) (Hh R : Nat → Rat) (lo : Nat) (α : Rat) (g : Q2)
    (hR : ∀ k, lo≤k → R k=0) : ∀ (K : List Nat) (acc : Nat), chainOK lo acc K=true →
    (∀ v, inM acc v=true → heightsAt Hh R v=α+dot2 g (P v)) →
    ∀ v, inM (chainAcc acc K) v=true → heightsAt Hh R v=α+dot2 g (P v)
  | [], _, _, hacc => hacc
  | k::K, acc, hc, hacc => by
    rw [chainOK_cons'] at hc
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hk,hlo⟩,h0⟩,h1⟩,h2⟩,hrest⟩ := hc
    apply chain_affine P hP Hh R lo α g hR K _ hrest
    intro v hv
    rw [inM_or,Bool.or_eq_true,inM_pow,decide_eq_true_eq] at hv
    rcases hv with hv|hv
    · exact hacc v hv
    · subst hv
      have hk' : k<activeBirths.length := by rw [activeBirths_length]; exact hk
      rw [bsk_eq k hk'] at h0 h1 h2 ⊢
      exact birth_affine P hP Hh R k hk' (hR k hlo) α g (hacc _ h0) (hacc _ h1) (hacc _ h2)

theorem nondeg_of_triNd (P : Nat → Q2) (hP : ∀ v, v<285 → P v=fpPt v) (t : Nat × Nat × Nat)
    (ha : t.1<285) (hb : t.2.1<285) (hc : t.2.2<285) (h : triNd t=true) : Nondeg P t := by
  unfold triNd at h
  unfold Nondeg
  rw [hP _ ha,hP _ hb,hP _ hc]
  intro h0
  have := fpPt_det t.1 t.2.1 t.2.2 (by omega) (by omega) (by omega)
  rw [h0,Rat.zero_mul] at this
  have h' : ldet (fpLook t.1) (fpLook t.2.1) (fpLook t.2.2)=0 := by exact_mod_cast this.symm
  exact absurd h' (of_decide_eq_true h)

theorem seeds_affine (P : Nat → Q2) (H : Nat → Rat) (t : Nat × Nat × Nat) (hd : Nondeg P t) :
    AffineOn P H (fm t) := by
  obtain ⟨e1,e2⟩ := gradient_dot P H t hd
  refine ⟨H t.1-dot2 (gradient P H t) (P t.1),gradient P H t,fun v hv => ?_⟩
  have lin : ∀ a b : Q2, dot2 (gradient P H t) (sub2 b a)=dot2 (gradient P H t) b-dot2 (gradient P H t) a := by
    intro a b; generalize gradient P H t=G; obtain ⟨G1,G2⟩ := G; obtain ⟨a1,a2⟩ := a; obtain ⟨b1,b2⟩ := b
    simp only [sub2_def,dot2_def]; grind
  rcases (inM_fm t v).mp hv with h|h|h <;> subst h
  · grind
  · rw [lin] at e1; grind
  · rw [lin] at e2; grind

theorem birth_lbl (j : Nat) (hj : j<136) :
    (bsk j).1<285 ∧ (bsk j).2.1<285 ∧ (bsk j).2.2.1<285 ∧ (bsk j).2.2.2<285 := by
  have hj' : j<activeBirths.length := by rw [activeBirths_length]; exact hj
  have hb := bary_at j hj'
  unfold baryOK at hb
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
  rw [bsk_eq j hj']
  exact ⟨hb.1.1.1.2,hb.1.1.2,hb.1.2,hb.2⟩

theorem region_at (j : Nat) (hj : j<136) : regionOK j=true ∧ ∀ m, m<3 → subOK j m=true := by
  have := List.all_eq_true.mp regions_ok j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at this
  exact ⟨this.1,this.2⟩

/-- **`heightsAt Hh R` is affine on the birth region `regM j`** when `R k = 0` for every `k ≥ j`. -/
theorem regionM_affine (P : Nat → Q2) (hP : ∀ v, v<285 → P v=fpPt v) (Hh R : Nat → Rat) (j : Nat) (hj : j<136)
    (hR : ∀ k, j≤k → R k=0) : AffineOn P (heightsAt Hh R) (regM.getD j 0) := by
  have hr := (region_at j hj).1
  unfold regionOK at hr
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨⟨hnd,hch⟩,hacc⟩,_⟩ := hr
  obtain ⟨_,l1,l2,l3⟩ := birth_lbl j hj
  obtain ⟨α,g,hs⟩ := seeds_affine P (heightsAt Hh R) (parTri j) (nondeg_of_triNd P hP _ l1 l2 l3 hnd)
  refine ⟨α,g,fun v hv => ?_⟩
  rw [←hacc] at hv
  exact chain_affine P hP Hh R j α g hR _ _ hch hs v hv

theorem subSeeds_lbl (j m : Nat) (hj : j<136) :
    (subSeeds j m).1<285 ∧ (subSeeds j m).2.1<285 ∧ (subSeeds j m).2.2<285 := by
  obtain ⟨l0,l1,l2,l3⟩ := birth_lbl j hj
  unfold subSeeds
  split
  · exact ⟨l0,l2,l3⟩
  · split
    · exact ⟨l0,l1,l3⟩
    · exact ⟨l0,l1,l2⟩

/-- The same on the sub-region `subM j m` when `R k = 0` for every `k > j`. -/
theorem subM_affine (P : Nat → Q2) (hP : ∀ v, v<285 → P v=fpPt v) (Hh R : Nat → Rat) (j m : Nat) (hj : j<136)
    (hm : m<3) (hR : ∀ k, j+1≤k → R k=0) : AffineOn P (heightsAt Hh R) ((subM.getD j []).getD m 0) := by
  have hr := (region_at j hj).2 m hm
  unfold subOK at hr
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨hnd,hch⟩,hacc⟩ := hr
  obtain ⟨l1,l2,l3⟩ := subSeeds_lbl j m hj
  obtain ⟨α,g,hs⟩ := seeds_affine P (heightsAt Hh R) (subSeeds j m) (nondeg_of_triNd P hP _ l1 l2 l3 hnd)
  refine ⟨α,g,fun v hv => ?_⟩
  rw [←hacc] at hv
  exact chain_affine P hP Hh R (j+1) α g hR _ _ hch hs v hv

theorem fold_off (j sp : Nat) : ∀ (l : List BirthRec) (n : Nat) (H : Nat → Rat), (∀ v, inM sp v=false → H v=0) →
    suppChk j sp n (l.map skelOf)=true → ∀ v, inM sp v=false →
    (l.zipIdx n).foldl (fun H p => birthStep H p.1 (reliefUnit j 1 p.2)) H v=0
  | [], _, _, hH, _, v, hv => hH v hv
  | b::l, n, H, hH, hc, v, hv => by
    rw [List.zipIdx_cons,List.foldl_cons]
    rw [List.map_cons] at hc
    rw [suppChk_cons'] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hb,hl⟩ := hc
    apply fold_off j sp l (n+1) _ _ hl v hv
    intro w hw
    unfold birthStep
    split
    · rename_i hwb
      subst hwb
      change (inM sp b.1 || (n != j && !inM sp b.2.1.1 && !inM sp b.2.1.2.1 && !inM sp b.2.1.2.2))=true at hb
      rw [hw] at hb
      simp only [Bool.false_or,Bool.and_eq_true,bne_iff_ne,ne_eq,Bool.not_eq_true'] at hb
      obtain ⟨⟨⟨hnj,h0⟩,h1⟩,h2⟩ := hb
      rw [hH _ h0,hH _ h1,hH _ h2]
      unfold reliefUnit
      simp only [hnj,↓reduceIte]
      grind
    · exact hH w hw

/-- **The response of relief `j` vanishes off its support mask `spM j`.** -/
theorem reliefResponse_off (j : Nat) (hj : j<136) (v : Nat) (hv : inM (spM.getD j 0) v=false) :
    reliefResponse j v=0 := by
  have hc : suppChk j (spM.getD j 0) 0 birthSkel=true := List.all_eq_true.mp supp_ok j (List.mem_range.mpr hj)
  rw [←skel_ok] at hc
  unfold reliefResponse heightsAt
  exact fold_off j _ activeBirths 0 reliefZero (fun _ _ => rfl) hc v hv

/-- **`curvSym` with `r_j` vanishes on any star missing the support of `r_j`.** -/
theorem curvSym_resp_off (P : Nat → Q2) (star : List (Nat × Nat × Nat)) (H : Nat → Rat) (j : Nat) (hj : j<136)
    (hoff : ∀ f, f∈star → noneInM f (spM.getD j 0)=true) : curvSym P star H (reliefResponse j)=0 :=
  curvSym_off P star H _ _ (reliefResponse_off j hj) hoff

/-! ## 5. The upper stars -/

/-- The counterclockwise star of the upper-footprint vertex `z` (`starTab`). -/
def ustar (z : Nat) : List (Nat × Nat × Nat) := (starTab.lookup z).getD []

/-- The 155 interior upper vertices whose star meets a birth region. -/
def starVerts : List Nat := starTab.map Prod.fst

theorem lookup_mem' {β : Type} : ∀ (l : List (Nat × β)) (z : Nat), z∈l.map Prod.fst →
    ∃ b, l.lookup z=some b ∧ (z,b)∈l
  | [], _, h => by simp at h
  | (k,b)::l, z, h => by
    rw [List.lookup_cons]
    by_cases e : z=k
    · subst e; simp
    · have : (z==k)=false := by simp [e]
      rw [this]
      simp only [List.map_cons,List.mem_cons] at h
      rcases h with h|h
      · exact absurd h e
      · obtain ⟨b',h1,h2⟩ := lookup_mem' l z h
        exact ⟨b',h1,List.mem_cons_of_mem _ h2⟩

theorem ustar_mem (z : Nat) (hz : z∈starVerts) : (z,ustar z)∈starTab := by
  obtain ⟨b,h1,h2⟩ := lookup_mem' starTab z hz
  unfold ustar; rw [h1]; exact h2

theorem ustar_nd (z : Nat) (hz : z∈starVerts) (f : Nat × Nat × Nat) (hf : f∈ustar z) : faceNd f=true :=
  List.all_eq_true.mp (List.all_eq_true.mp stars_nd _ (ustar_mem z hz)) f hf

theorem ustar_nondeg (P : Nat → Q2) (hP : ∀ v, v<285 → P v=fpPt v) (z : Nat) (hz : z∈starVerts)
    (f : Nat × Nat × Nat) (hf : f∈ustar z) : Nondeg P f := by
  have h := ustar_nd z hz f hf
  unfold faceNd at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hpos⟩ := h
  apply nondeg_of_triNd P hP f ha hb hc
  unfold triNd; simp only [decide_eq_true_eq]; omega

theorem ustar_cert (z : Nat) (hz : z∈starVerts) : starCert z (ustar z)=true := by
  have h := List.all_eq_true.mp stars_cert (z,ustar z) (ustar_mem z hz)
  exact h

/-- Every face of `ustar z` is an upper footprint face containing `z`. -/
theorem ustar_upper (z : Nat) (hz : z∈starVerts) (f : Nat × Nat × Nat) (hf : f∈ustar z) :
    f∈extFaces0.take 561 ∧ (z=f.1 ∨ z=f.2.1 ∨ z=f.2.2) := by
  have h := ustar_cert z hz
  unfold starCert at h
  simp only [Bool.and_eq_true,List.all_eq_true] at h
  have := h.1.1 f hf
  simp only [List.contains_iff_mem] at this
  rw [←upperLit_eq]
  exact ⟨this.1,(inM_fm f z).mp this.2⟩

/-- Every upper footprint face containing `z` occurs in `ustar z`. -/
theorem ustar_complete (z : Nat) (hz : z∈starVerts) (f : Nat × Nat × Nat) (hf : f∈extFaces0.take 561)
    (hzf : z=f.1 ∨ z=f.2.1 ∨ z=f.2.2) : f∈ustar z := by
  have h := ustar_cert z hz
  unfold starCert at h
  simp only [Bool.and_eq_true,List.all_eq_true] at h
  rw [←upperLit_eq] at hf
  have := h.2 f hf
  rw [(inM_fm f z).mpr hzf] at this
  simpa using this

/-- Consecutive faces of `ustar z` are counterclockwise neighbours around `z`. -/
theorem ustar_ccw (z : Nat) (hz : z∈starVerts) (p : (Nat × Nat × Nat) × (Nat × Nat × Nat)) (hp : p∈cycPairs (ustar z)) :
    (nextOf z p.1).2=(nextOf z p.2).1 := by
  have h := ustar_cert z hz
  unfold starCert at h
  simp only [Bool.and_eq_true,List.all_eq_true] at h
  simpa using h.1.2 p hp

/-! ## 6. Corollary 6.3(a) and the localisation on the upper stars -/

theorem range'_chunk (j : Nat) (hj : j<136) :
    (0≤j ∧ j<0+20) ∨ (20≤j ∧ j<20+20) ∨ (40≤j ∧ j<40+20) ∨ (60≤j ∧ j<60+20) ∨ (80≤j ∧ j<80+20) ∨
    (100≤j ∧ j<100+20) ∨ (120≤j ∧ j<120+16) := by omega

theorem pairs_at (j : Nat) (hj : j<136) (zs : Nat × List (Nat × Nat × Nat)) (hz : zs∈starTab) :
    starM (regM.getD j 0) (spM.getD j 0) zs.2=true := by
  have key : ∀ a n, pairsChk a n=true → a≤j → j<a+n → starM (regM.getD j 0) (spM.getD j 0) zs.2=true := by
    intro a n h h1 h2
    exact List.all_eq_true.mp (List.all_eq_true.mp h j (List.mem_range'_1.mpr ⟨h1,h2⟩)) zs hz
  rcases range'_chunk j hj with h|h|h|h|h|h|h
  · exact key _ _ pairs_ok0 h.1 h.2
  · exact key _ _ pairs_ok1 h.1 h.2
  · exact key _ _ pairs_ok2 h.1 h.2
  · exact key _ _ pairs_ok3 h.1 h.2
  · exact key _ _ pairs_ok4 h.1 h.2
  · exact key _ _ pairs_ok5 h.1 h.2
  · exact key _ _ pairs_ok6 h.1 h.2

theorem loc_at (j : Nat) (hj : j<136) (zs : Nat × List (Nat × Nat × Nat)) (hz : zs∈starTab) :
    locM j zs.1 zs.2=true := by
  have key : ∀ a n, locChk a n=true → a≤j → j<a+n → locM j zs.1 zs.2=true := by
    intro a n h h1 h2
    exact List.all_eq_true.mp (List.all_eq_true.mp h j (List.mem_range'_1.mpr ⟨h1,h2⟩)) zs hz
  rcases range'_chunk j hj with h|h|h|h|h|h|h
  · exact key _ _ loc_ok0 h.1 h.2
  · exact key _ _ loc_ok1 h.1 h.2
  · exact key _ _ loc_ok2 h.1 h.2
  · exact key _ _ loc_ok3 h.1 h.2
  · exact key _ _ loc_ok4 h.1 h.2
  · exact key _ _ loc_ok5 h.1 h.2
  · exact key _ _ loc_ok6 h.1 h.2

/-- Any heights affine on the region of birth `j` are invisible to `r_j` on the upper stars. -/
theorem curvSym_region_resp (P : Nat → Q2) (hP : ∀ v, v<285 → P v=fpPt v) (H : Nat → Rat) (z : Nat)
    (hz : z∈starVerts) (j : Nat) (hj : j<136) (hH : AffineOn P H (regM.getD j 0)) :
    curvSym P (ustar z) H (reliefResponse j)=0 :=
  curvSym_region P (ustar z) H _ _ _ (reliefResponse_off j hj) hH (ustar_nondeg P hP z hz)
    (pairs_at j hj _ (ustar_mem z hz))

/-- **No linear term (AMB Lemma 6.2(1)/(2) on the upper stars).** -/
theorem curvSym_base_zero (P : Nat → Q2) (hP : ∀ v, v<285 → P v=fpPt v) (Hh : Nat → Rat) (z : Nat)
    (hz : z∈starVerts) (j : Nat) (hj : j<136) :
    curvSym P (ustar z) (heightsAt Hh reliefZero) (reliefResponse j)=0 :=
  curvSym_region_resp P hP _ z hz j hj (regionM_affine P hP Hh reliefZero j hj (fun _ _ => rfl))

/-- **No cross term (AMB Lemma 6.2(3) on the upper stars).** -/
theorem curvSym_cross_zero (P : Nat → Q2) (hP : ∀ v, v<285 → P v=fpPt v) (z : Nat) (hz : z∈starVerts)
    (i j : Nat) (hi : i<136) (hj : j<136) (hij : i≠j) :
    curvSym P (ustar z) (reliefResponse i) (reliefResponse j)=0 := by
  rcases Nat.lt_or_gt_of_ne hij with h|h
  · exact curvSym_region_resp P hP _ z hz j hj (regionM_affine P hP reliefZero (reliefUnit i 1) j hj
      (fun k hk => by unfold reliefUnit; simp only [show k≠i by omega,↓reduceIte]))
  · rw [curvSym_comm]
    exact curvSym_region_resp P hP _ z hz i hi (regionM_affine P hP reliefZero (reliefUnit j 1) i hi
      (fun k hk => by unfold reliefUnit; simp only [show k≠j by omega,↓reduceIte]))

/-- **AMB Corollary 6.3(a) on the upper stars, unconditional:**
`κ_z(heightsAt Hh R) = κ_z(heightsAt Hh 0) + Σ_{j<136} R_j² κ_z(r_j)`. -/
theorem starCurv_ustar (P : Nat → Q2) (hP : ∀ v, v<285 → P v=fpPt v) (Hh R : Nat → Rat) (z : Nat)
    (hz : z∈starVerts) :
    starCurv P (ustar z) (heightsAt Hh R)=
      starCurv P (ustar z) (heightsAt Hh reliefZero)+psum 136 (fun j => R j*R j*starCurv P (ustar z) (reliefResponse j)) :=
  starCurv_heightsAt P _ Hh R (fun j hj => curvSym_base_zero P hP Hh z hz j hj)
    (fun i j hi hj hij => curvSym_cross_zero P hP z hz i j hi hj hij)

/-- **Localisation:** off `{z_j} ∪ parents(j)`, the response `r_j` is flat on the upper star. -/
theorem reliefResponse_flat (P : Nat → Q2) (hP : ∀ v, v<285 → P v=fpPt v) (z : Nat) (hz : z∈starVerts)
    (j : Nat) (hj : j<136) (h0 : z≠(bsk j).1) (h1 : z≠(bsk j).2.1) (h2 : z≠(bsk j).2.2.1) (h3 : z≠(bsk j).2.2.2) :
    FlatOn P (ustar z) (reliefResponse j) := by
  have hl := loc_at j hj _ (ustar_mem z hz)
  unfold locM at hl
  simp only [Bool.or_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true,List.mem_range] at hl
  rcases hl with ((((h|h)|h)|h)|h)|⟨m,hm,h⟩
  · exact absurd h h0
  · exact absurd h h1
  · exact absurd h h2
  · exact absurd h h3
  · exact flatOn_of_off P _ _ _ (reliefResponse_off j hj) h
  · exact flatOn_of_affine P _ _ _ (ustar_nondeg P hP z hz) h
      (subM_affine P hP reliefZero (reliefUnit j 1) j m hj hm
        (fun k hk => by unfold reliefUnit; simp only [show k≠j by omega,↓reduceIte]))

/-- **`a_{z,j} = κ_z(r_j) = 0` unless `z ∈ {z_j} ∪ parents(j)`.** -/
theorem starCurv_resp_local (P : Nat → Q2) (hP : ∀ v, v<285 → P v=fpPt v) (z : Nat) (hz : z∈starVerts)
    (j : Nat) (hj : j<136) (h0 : z≠(bsk j).1) (h1 : z≠(bsk j).2.1) (h2 : z≠(bsk j).2.2.1) (h3 : z≠(bsk j).2.2.2) :
    starCurv P (ustar z) (reliefResponse j)=0 :=
  starCurv_of_flat P _ _ (reliefResponse_flat P hP z hz j hj h0 h1 h2 h3)

/-- The footprint hypothesis gives the point hypothesis used above. -/
theorem points_of_footprint (P : Nat → Q2) (N : Nat) (hP : FootprintAt P N) : ∀ v, v<285 → P v=fpPt v := by
  intro v hv
  have := hP v (by omega)
  rwa [sourceShift_small N v hv] at this

end ConvexUnfolding.SectionI.Ext
