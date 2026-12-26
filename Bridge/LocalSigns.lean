import Bridge.LocalView
import ConvexUnfolding.Nets.TheoremT.ConBody
import ConvexUnfolding.Nets.Tables.H1SignedFrame

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.LocalSigns

open ConvexUnfolding TriangleSemantics MaskPermutation AffineNormalization
open ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.Registered

variable {F n : Nat} {X L : Nat → Triangle Rat} {U : Nat → Fin 3 → Point Rat}
  {W C Γ : Rat}

theorem restrict (idx : Nat → Nat) (bound : ∀ i, i < n → idx i < F)
    {A : Rat × Rat × Rat → Prop} (rows : CorTF F X L U A C Γ) :
    CorTF n (fun i => X (idx i)) (fun i => L (idx i)) (fun i => U (idx i)) A C Γ :=
  ⟨fun f g a b c hf hg => rows.1 _ _ a b c (bound f hf) (bound g hg),
   fun f g a b c hf hg => rows.2 _ _ a b c (bound f hf) (bound g hg)⟩

theorem rebind {A : Rat × Rat × Rat → Prop} {L' : Nat → Triangle Rat}
    {U' : Nat → Fin 3 → Point Rat} (rows : CorTF n X L U A C Γ)
    (layout : ∀ f, f < n → L f = L' f) (field : ∀ f, f < n → U f = U' f) :
    CorTF n X L' U' A C Γ := by
  have zero (f g : Nat) (hf : f < n) (hg : g < n) (a b c : Rat × Rat × Rat) :
      Dval L f g a b c = Dval L' f g a b c := by
    simp only [Dval, layout f hf, layout g hg]
  have first (f g : Nat) (hf : f < n) (hg : g < n) (a b c : Rat × Rat × Rat) :
      D1val L U f g a b c = D1val L' U' f g a b c := by
    simp only [D1val, cornerTri, layout f hf, layout g hg, field f hf, field g hg]
  constructor
  · intro f g a b c hf hg ha hb hc margin
    apply rows.1 f g a b c hf hg ha hb hc
    rw [zero f g hf hg]
    exact margin
  · intro f g a b c hf hg ha hb hc tie margin
    apply rows.2 f g a b c hf hg ha hb hc
    · rw [zero f g hf hg]
      exact tie
    · rw [first f g hf hg]
      exact margin

private def positions (ord : Nat → Order) (i : Nat) : CP.P3 :=
  ((ord i).first, (ord i).second, (ord i).third)

private theorem perm (ord : Nat → Order) (i : Nat) : CP.Perm3 (positions ord i) := by
  unfold positions
  cases ord i <;> decide

def draw (idx : Nat → Nat) (ord : Nat → Order) (sign : Rat) (X : Nat → Triangle Rat) :
    Nat → Triangle Rat :=
  fun i => mapTriangle (h1Signed sign) (permute (ord i) (X (idx i)))

def velocity (idx : Nat → Nat) (ord : Nat → Order) (sign : Rat)
    (U : Nat → Fin 3 → Point Rat) : Nat → Fin 3 → Point Rat :=
  fun i k => h1Signed sign (U (idx i) ((ord i).index k))

theorem disk (idx : Nat → Nat) (bound : ∀ i, i < n → idx i < F)
    (ord : Nat → Order) (sign : Rat) (hs : sign = 1 ∨ sign = -1)
    (rows : CorTF F X L U (AdmW W) C Γ) :
    CorTF n (draw idx ord sign X) (draw idx ord sign L)
      (velocity idx ord sign U) (AdmW W) C Γ := by
  have localRows := restrict idx bound rows
  have ordered := CP.corTF_pt _ _ _ _ _ _ _ localRows
    (positions ord) (perm ord) (CP.admW_place W)
  exact h1_signed_corT sign hs _ _ _ _ _ _ _ ordered

theorem diskPull (idx : Nat → Nat) (bound : ∀ i, i < n → idx i < F)
    (ord : Nat → Order) (sign : Rat) (hs : sign = 1 ∨ sign = -1)
    (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (rows : CorTF F X L U (AdmW W) C Γ) :
    CorTF n (draw idx ord sign (inverseLayout s t X))
      (draw idx ord sign (inverseLayout s t L))
      (velocity idx ord sign (pulledField s t U)) (AdmW W) C Γ :=
  disk idx bound ord sign hs
    (corT_pullback s t hd hg _ _ _ _ (AdmW W) (fun _ h => h.1) C Γ rows)

theorem pullWitness (idx : Nat → Nat) (bound : ∀ i, i < n → idx i < F)
    (inj : ∀ i j, i < n → j < n → idx i = idx j → i = j)
    (ord : Nat → Order) (sign : Rat) (hs : sign = 1 ∨ sign = -1)
    (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (hit : OverlapWitness n (draw idx ord sign (inverseLayout s t X))) :
    OverlapWitness F X := by
  let localX := fun i => inverseLayout s t X (idx i)
  have unsigned := h1_signed_overlap n (CP.pX (positions ord) localX) sign hs hit
  have unpermuted := CP.overlap_pt n localX (positions ord) (perm ord) unsigned
  obtain ⟨i, j, p, hi, hj, ne, pi, pj⟩ := unpermuted
  apply h1_inverse_overlap F X s t hd hg
  exact ⟨idx i, idx j, p, bound _ hi, bound _ hj, fun eq => ne (inj i j hi hj eq), pi, pj⟩

theorem guard {M : MaskAdapter.Mesh} {r : Block} (copy : Obstruction.Copy M r)
    (bounds : ∀ i ∈ r.faces, i < M.faces.length)
    (ord : Nat → Order) (sign : Rat) (hs : sign = 1 ∨ sign = -1)
    (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (rows : CorTF M.faces.length X L U (AdmW 4) C Γ) :
    let idx := (LocalView.guardIndex copy bounds).num
    let Y := draw idx ord sign (inverseLayout s t X)
    CorTF templateFaces.length Y (draw idx ord sign (inverseLayout s t L))
      (velocity idx ord sign (pulledField s t U)) (AdmW 4) C Γ ∧
      (OverlapWitness templateFaces.length Y → Collision M X) := by
  let I := LocalView.guardIndex copy bounds
  refine ⟨diskPull I.num I.lt ord sign hs s t hd hg rows, ?_⟩
  intro hit
  obtain ⟨i, j, p, hi, hj, ne, pi, pj⟩ :=
    pullWitness I.num I.lt I.inject ord sign hs s t hd hg (X := X) hit
  exact ⟨i, j, hi, hj, ne, p, pi, pj⟩

end Bridge.LocalSigns
