module

public import ConvexUnfolding.Nets.Heights.HeightsAffine

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# M5: the stellar curvature `κ_z(R) = κ_z(0) + Σ_j a_{z,j} R_j²` (Corollary 6.3(a))

Module `ConvexUnfolding.Nets.Heights.Curvature`,
namespace `ConvexUnfolding.SectionI.Ext`. **Stable names for FIB:** `starCurv`,
`curvB`, `curvSym`, `starCurv_heightsAt`, `starCurv_heightsAt_flat`, `curvSym_flat`.

For a star (the list of faces `f_0, …, f_{n-1}` around a vertex, cyclically) with points `P` and
heights `H`, the vertex curvature is FHT's / FIB2's
`starCurv P star H = ½ Σ_i det(g_{f_i}, g_{f_{i+1}})` (indices mod `n`, `g_f = gradient P H f`).
It is the diagonal `curvB P star H H` of the bilinear form
`curvB P star H K = ½ Σ_i det(gradient P H f_i, gradient P K f_{i+1})`.

Proved (no hypotheses beyond those displayed):

* `gradient_add`, `gradient_smul`: X's `gradient` is linear in the heights (fixed points);
* `curvB` is bilinear (`curvB_addL/addR/smulL/smulR`);
* **`starCurv_heightsAt`** (Corollary 6.3(a) from its two premises): with the relief responses
  `w_j = reliefResponse j` (`heightsAt_expand`),
  `starCurv P star (heightsAt Hh R) = starCurv P star (heightsAt Hh 0) + Σ_{j<136} R_j² · starCurv P star w_j`
  provided (A) no linear term: `curvSym P star (heightsAt Hh 0) w_j = 0` for `j < 136`, and
  (B) no cross term: `curvSym P star w_i w_j = 0` for `i ≠ j < 136`
  (`curvSym H K = curvB H K + curvB K H`). So `a_{z,j} = starCurv P star w_j`, `c_z = κ_z(0)`.
* **`curvSym_flat`** (Lemma 6.2(2), algebraic core): if `H` has the same gradient on every face of
  the star, then `curvSym P star H K = 0` for every `K` (telescoping around the star).
* **`starCurv_heightsAt_flat`**: hence the curvature form holds whenever the base heights are flat
  on the star, and for every pair `i ≠ j` one of `w_i`, `w_j` is flat on the star.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.SectionI.HGT

/-! ## 1. `gradient` is linear in the heights -/

theorem gradient_def' (P : Nat → Q2) (H : Nat → Rat) (f : Nat × Nat × Nat) : gradient P H f=
    (((H f.2.1-H f.1)*(sub2 (P f.2.2) (P f.1)).2-(H f.2.2-H f.1)*(sub2 (P f.2.1) (P f.1)).2)/
        det2 (sub2 (P f.2.1) (P f.1)) (sub2 (P f.2.2) (P f.1)),
     ((sub2 (P f.2.1) (P f.1)).1*(H f.2.2-H f.1)-(sub2 (P f.2.2) (P f.1)).1*(H f.2.1-H f.1))/
        det2 (sub2 (P f.2.1) (P f.1)) (sub2 (P f.2.2) (P f.1))) := rfl

theorem gradient_add (P : Nat → Q2) (H1 H2 : Nat → Rat) (f : Nat × Nat × Nat) :
    gradient P (fun v => H1 v+H2 v) f=add2 (gradient P H1 f) (gradient P H2 f) := by
  simp only [gradient_def',add2_def,Prod.mk.injEq]
  generalize det2 (sub2 (P f.2.1) (P f.1)) (sub2 (P f.2.2) (P f.1))=d
  constructor <;> rw [Rat.div_def,Rat.div_def,Rat.div_def] <;> grind

theorem gradient_smul (P : Nat → Q2) (c : Rat) (H : Nat → Rat) (f : Nat × Nat × Nat) :
    gradient P (fun v => c*H v) f=scale2 c (gradient P H f) := by
  simp only [gradient_def',scale2_def,Prod.mk.injEq]
  generalize det2 (sub2 (P f.2.1) (P f.1)) (sub2 (P f.2.2) (P f.1))=d
  constructor <;> rw [Rat.div_def,Rat.div_def] <;> grind

/-! ## 2. The curvature and its bilinear form -/

/-- Rotation by one: `[a, b, …, z] ↦ [b, …, z, a]`. -/
def rot1 {α : Type} : List α → List α
  | [] => []
  | a::t => t++[a]

theorem rot1_length {α : Type} (l : List α) : (rot1 l).length=l.length := by
  cases l with
  | nil => rfl
  | cons a t => simp [rot1]

theorem mem_rot1 {α : Type} (l : List α) (x : α) (h : x∈rot1 l) : x∈l := by
  cases l with
  | nil => exact h
  | cons a t =>
    simp only [rot1,List.mem_append,List.mem_singleton] at h
    rcases h with h|h
    · exact List.mem_cons_of_mem _ h
    · subst h; exact List.mem_cons_self

/-- Cyclic consecutive pairs `(f_i, f_{i+1 mod n})`. -/
def cycPairs {α : Type} (l : List α) : List (α × α) := l.zip (rot1 l)

/-- `curvB P star H K = ½ Σ_i det(gradient P H f_i, gradient P K f_{i+1})`. -/
def curvB (P : Nat → Q2) (star : List (Nat × Nat × Nat)) (H K : Nat → Rat) : Rat :=
  qsum ((cycPairs star).map (fun fg => det2 (gradient P H fg.1) (gradient P K fg.2)))/2

/-- **The vertex curvature of a star** (`κ_z = ½ Σ det(g_{f_i}, g_{f_{i+1}})`). Stable name. -/
def starCurv (P : Nat → Q2) (star : List (Nat × Nat × Nat)) (H : Nat → Rat) : Rat := curvB P star H H

/-- Symmetrised form: `curvSym H K = curvB H K + curvB K H`. -/
def curvSym (P : Nat → Q2) (star : List (Nat × Nat × Nat)) (H K : Nat → Rat) : Rat :=
  curvB P star H K+curvB P star K H

theorem qsum_cons' (a : Rat) (l : List Rat) : qsum (a::l)=a+qsum l := rfl

theorem qsum_map_add {α : Type} (F G : α → Rat) : ∀ l : List α,
    qsum (l.map (fun x => F x+G x))=qsum (l.map F)+qsum (l.map G)
  | [] => by show (0:Rat)=0+0; grind
  | a::l => by simp only [List.map_cons,qsum_cons']; rw [qsum_map_add F G l]; grind

theorem qsum_map_smul {α : Type} (c : Rat) (F : α → Rat) : ∀ l : List α,
    qsum (l.map (fun x => c*F x))=c*qsum (l.map F)
  | [] => by show (0:Rat)=c*0; grind
  | a::l => by simp only [List.map_cons,qsum_cons']; rw [qsum_map_smul c F l]; grind

theorem curvB_addL (P star) (H1 H2 K : Nat → Rat) :
    curvB P star (fun v => H1 v+H2 v) K=curvB P star H1 K+curvB P star H2 K := by
  unfold curvB
  have : (fun fg : (Nat × Nat × Nat) × (Nat × Nat × Nat) => det2 (gradient P (fun v => H1 v+H2 v) fg.1) (gradient P K fg.2))=
      fun fg => det2 (gradient P H1 fg.1) (gradient P K fg.2)+det2 (gradient P H2 fg.1) (gradient P K fg.2) := by
    funext fg; rw [gradient_add,add2_def,det2_def,det2_def,det2_def]; grind
  rw [this,qsum_map_add]; grind

theorem curvB_addR (P star) (H K1 K2 : Nat → Rat) :
    curvB P star H (fun v => K1 v+K2 v)=curvB P star H K1+curvB P star H K2 := by
  unfold curvB
  have : (fun fg : (Nat × Nat × Nat) × (Nat × Nat × Nat) => det2 (gradient P H fg.1) (gradient P (fun v => K1 v+K2 v) fg.2))=
      fun fg => det2 (gradient P H fg.1) (gradient P K1 fg.2)+det2 (gradient P H fg.1) (gradient P K2 fg.2) := by
    funext fg; rw [gradient_add,add2_def,det2_def,det2_def,det2_def]; grind
  rw [this,qsum_map_add]; grind

theorem curvB_smulL (P star) (c : Rat) (H K : Nat → Rat) :
    curvB P star (fun v => c*H v) K=c*curvB P star H K := by
  unfold curvB
  have : (fun fg : (Nat × Nat × Nat) × (Nat × Nat × Nat) => det2 (gradient P (fun v => c*H v) fg.1) (gradient P K fg.2))=
      fun fg => c*det2 (gradient P H fg.1) (gradient P K fg.2) := by
    funext fg; rw [gradient_smul,scale2_def,det2_def,det2_def]; grind
  rw [this,qsum_map_smul]; grind

theorem curvB_smulR (P star) (c : Rat) (H K : Nat → Rat) :
    curvB P star H (fun v => c*K v)=c*curvB P star H K := by
  unfold curvB
  have : (fun fg : (Nat × Nat × Nat) × (Nat × Nat × Nat) => det2 (gradient P H fg.1) (gradient P (fun v => c*K v) fg.2))=
      fun fg => c*det2 (gradient P H fg.1) (gradient P K fg.2) := by
    funext fg; rw [gradient_smul,scale2_def,det2_def,det2_def]; grind
  rw [this,qsum_map_smul]; grind

/-! ## 3. Flat heights contribute nothing to the symmetric form (Lemma 6.2(2), algebraic core) -/

theorem qsum_rotate1 {α : Type} (F : α → Rat) (l : List α) : qsum ((rot1 l).map F)=qsum (l.map F) := by
  cases l with
  | nil => rfl
  | cons a t =>
    show qsum ((t++[a]).map F)=_
    rw [List.map_append,qsum_append]
    simp only [List.map_cons,List.map_nil,qsum_cons']
    show qsum (t.map F)+(F a+0)=F a+qsum (t.map F)
    grind

theorem qsum_cyc_fst {α : Type} (F : α → Rat) (l : List α) : qsum ((cycPairs l).map (fun p => F p.1))=qsum (l.map F) := by
  unfold cycPairs
  have e : (l.zip (rot1 l)).map (fun p => F p.1)=((l.zip (rot1 l)).map Prod.fst).map F := by
    rw [List.map_map]; rfl
  rw [e,List.map_fst_zip (by rw [rot1_length]; exact Nat.le_refl _)]

theorem qsum_cyc_snd {α : Type} (F : α → Rat) (l : List α) : qsum ((cycPairs l).map (fun p => F p.2))=qsum (l.map F) := by
  unfold cycPairs
  have e : (l.zip (rot1 l)).map (fun p => F p.2)=((l.zip (rot1 l)).map Prod.snd).map F := by
    rw [List.map_map]; rfl
  rw [e,List.map_snd_zip (by rw [rot1_length]; exact Nat.le_refl _),qsum_rotate1]

/-- **A height field with one gradient `g` on every face of the star is invisible to the
symmetric curvature form.** -/
theorem curvSym_flat (P : Nat → Q2) (star : List (Nat × Nat × Nat)) (H K : Nat → Rat) (g : Q2)
    (hH : ∀ f, f∈star → gradient P H f=g) : curvSym P star H K=0 := by
  unfold curvSym curvB
  have e1 : (cycPairs star).map (fun fg => det2 (gradient P H fg.1) (gradient P K fg.2))=
      (cycPairs star).map (fun fg => det2 g (gradient P K fg.2)) := by
    apply List.map_congr_left
    intro fg hfg
    rw [hH fg.1 (List.of_mem_zip hfg).1]
  have e2 : (cycPairs star).map (fun fg => det2 (gradient P K fg.1) (gradient P H fg.2))=
      (cycPairs star).map (fun fg => -det2 g (gradient P K fg.1)) := by
    apply List.map_congr_left
    intro fg hfg
    have hm : fg.2∈star := mem_rot1 star _ (List.of_mem_zip hfg).2
    rw [hH fg.2 hm,det2_def,det2_def]; grind
  rw [e1,e2,qsum_cyc_snd (fun f => det2 g (gradient P K f)),
    qsum_cyc_fst (fun f => -det2 g (gradient P K f)),
    show (fun f => -det2 g (gradient P K f))=(fun f => (-1)*det2 g (gradient P K f)) by funext f; grind,
    qsum_map_smul]
  grind

/-! ## 4. Corollary 6.3(a): the curvature is diagonal in the reliefs -/

section Diag
variable (P : Nat → Q2) (star : List (Nat × Nat × Nat)) (H0 : Nat → Rat) (w : Nat → Nat → Rat) (R : Nat → Rat)

/-- `H0 + Σ_{j<n} R_j w_j`. -/
def partialH (n : Nat) : Nat → Rat := fun v => H0 v+psum n (fun j => R j*w j v)

theorem partialH_succ (n : Nat) :
    partialH H0 w R (n+1)=fun v => partialH H0 w R n v+R n*w n v := by
  funext v; unfold partialH; rw [psum_succ]; grind

theorem curvSym_partial (K : Nat → Rat) : ∀ n,
    curvSym P star (partialH H0 w R n) K=curvSym P star H0 K+psum n (fun j => R j*curvSym P star (w j) K)
  | 0 => by
    have : partialH H0 w R 0=H0 := by funext v; unfold partialH; rw [psum_zero]; grind
    rw [this,psum_zero]; grind
  | n+1 => by
    have ih := curvSym_partial K n
    rw [partialH_succ,psum_succ]
    unfold curvSym at ih ⊢
    rw [curvB_addL,curvB_addR,curvB_smulL,curvB_smulR]
    grind

theorem starCurv_partial (hA : ∀ j, j<n → curvSym P star H0 (w j)=0)
    (hB : ∀ i j, i<n → j<n → i≠j → curvSym P star (w i) (w j)=0) :
    starCurv P star (partialH H0 w R n)=starCurv P star H0+psum n (fun j => R j*R j*starCurv P star (w j)) := by
  induction n with
  | zero =>
    have : partialH H0 w R 0=H0 := by funext v; unfold partialH; rw [psum_zero]; grind
    rw [this,psum_zero]; grind
  | succ n ih =>
    have hs : curvSym P star (partialH H0 w R n) (w n)=0 := by
      rw [curvSym_partial]
      rw [hA n (by omega)]
      have : psum n (fun j => R j*curvSym P star (w j) (w n))=psum n (fun _ => (0:Rat)*0) := by
        apply psum_congr; intro j hj; rw [hB j n (by omega) (by omega) (by omega)]; grind
      rw [this,psum_mul]; grind
    have ih' := ih (fun j hj => hA j (by omega)) (fun i j hi hj => hB i j (by omega) (by omega))
    rw [partialH_succ,psum_succ]
    unfold starCurv at ih' ⊢
    unfold curvSym at hs
    rw [curvB_addL,curvB_addR,curvB_addR,curvB_smulL,curvB_smulR,curvB_smulL,curvB_smulR]
    have : curvB P star (partialH H0 w R n) (w n)+curvB P star (w n) (partialH H0 w R n)=0 := hs
    grind

end Diag

/-- **Corollary 6.3(a), the curvature form** on `heightsAt`: under (A) no linear and (B) no cross
terms, `κ_z(R) = κ_z(0) + Σ_{j<136} R_j² a_{z,j}` with `a_{z,j} = starCurv P star (reliefResponse j)`. -/
theorem starCurv_heightsAt (P : Nat → Q2) (star : List (Nat × Nat × Nat)) (Hh R : Nat → Rat)
    (hA : ∀ j, j<136 → curvSym P star (heightsAt Hh reliefZero) (reliefResponse j)=0)
    (hB : ∀ i j, i<136 → j<136 → i≠j → curvSym P star (reliefResponse i) (reliefResponse j)=0) :
    starCurv P star (heightsAt Hh R)=
      starCurv P star (heightsAt Hh reliefZero)+psum 136 (fun j => R j*R j*starCurv P star (reliefResponse j)) := by
  have e : heightsAt Hh R=partialH (heightsAt Hh reliefZero) reliefResponse R 136 := by
    funext v; unfold partialH; exact heightsAt_expand Hh R v
  rw [e]
  exact starCurv_partial P star _ _ R hA hB

/-- `H` has one gradient on the whole star. -/
def FlatOn (P : Nat → Q2) (star : List (Nat × Nat × Nat)) (H : Nat → Rat) : Prop :=
  ∃ g, ∀ f, f∈star → gradient P H f=g

/-- **The curvature form from flatness**: if the base heights are flat on the star, and for every
pair `i ≠ j` one of the two relief responses is flat on the star, then
`κ_z(R) = κ_z(0) + Σ_j R_j² a_{z,j}`. -/
theorem starCurv_heightsAt_flat (P : Nat → Q2) (star : List (Nat × Nat × Nat)) (Hh R : Nat → Rat)
    (hA : FlatOn P star (heightsAt Hh reliefZero))
    (hB : ∀ i j, i<136 → j<136 → i≠j → FlatOn P star (reliefResponse i) ∨ FlatOn P star (reliefResponse j)) :
    starCurv P star (heightsAt Hh R)=
      starCurv P star (heightsAt Hh reliefZero)+psum 136 (fun j => R j*R j*starCurv P star (reliefResponse j)) := by
  apply starCurv_heightsAt
  · intro j _
    obtain ⟨g,hg⟩ := hA
    exact curvSym_flat P star _ _ g hg
  · intro i j hi hj hij
    rcases hB i j hi hj hij with ⟨g,hg⟩|⟨g,hg⟩
    · exact curvSym_flat P star _ _ g hg
    · have := curvSym_flat P star _ (reliefResponse i) g hg
      unfold curvSym at this ⊢; grind

end ConvexUnfolding.SectionI.Ext
