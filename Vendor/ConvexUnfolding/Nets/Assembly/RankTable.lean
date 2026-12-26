module

public import ConvexUnfolding.Nets.Exterior.AsmRelabel
public import ConvexUnfolding.Nets.Exterior.BodyFaces
public import ConvexUnfolding.Nets.Canonical.BodyLayout
public import ConvexUnfolding.Nets.Exterior.PyBlueprintData

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The rank table of the fixed faces: `actIdx N (phiN N i) = c_i + k_i (N - 1)`

For the 1800 fixed faces `i < 1800` (local numbering of `AsmRelabel`: `0, 1, 2` the restored
source faces, `3 + q` the source-free face `q`) and every `N ≥ 1`:

* `actIdx_count`: the serializer rank `actIdx N f` (position of the sorted triple of face `f`
  among the lexicographically sorted triples) is the number of faces whose sorted triple is
  lexicographically smaller (`countP`; no distinctness of triples is used);
* `tri_phiN`: the sorted triple of the fixed face `phiN N i` is `Tg N i`
  (`(0,2,285)`, `(1,2,285)`, `(0,1,284+N)`, or the shifted sorted source-free triple);
* **`rank_closed`**: `actIdx N (phiN N i) = cOf i + kOf i * (N - 1)` with the `N`-free
  constants `cOf i = actIdx 1 (phiN 1 i)` and `kOf i ≤ 2` (`kOf_le`);
  the source faces `(0,285+j,286+j)`, `(1,285+j,286+j)` (`j < N-1`) contribute `kOf i` each step
  (`labels_cnt`, by induction on `SourceRows.labels`); every other comparison is `N`-free;
* **`rank_le_indep`**: the order of the ranks of two fixed faces does not depend on `N ≥ 1`
  (`rank_le_iff`: rank order = lexicographic order of `Tg N`, and `tg_cmp_indep`).

Everything is symbolic: no kernel evaluation over the 1797 faces is needed, because the
registered program (module `ConvexUnfolding.Nets.Assembly.AsmProgram`) only *emits* `cOf i`, `kOf i` through a
decision tree, whose `PolyTime` proof evaluates nothing.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionC.HistoryPlan (mapLabels)

/-! ### The lexicographic order on triples -/

/-- Strict lexicographic order (`a < b` iff not `b ≤ a`). -/
def lexLt3 (a b : Tri) : Bool := !lexLe3 b a

theorem lexLe3_iff (a b : Tri) : lexLe3 a b=true ↔
    (a.1<b.1 ∨ (a.1=b.1 ∧ (a.2.1<b.2.1 ∨ (a.2.1=b.2.1 ∧ a.2.2≤b.2.2)))) := by
  simp only [lexLe3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

theorem lexLe3_iff3 (a1 a2 a3 b1 b2 b3 : Nat) : lexLe3 (a1, a2, a3) (b1, b2, b3)=true ↔
    (a1<b1 ∨ (a1=b1 ∧ (a2<b2 ∨ (a2=b2 ∧ a3≤b3)))) := lexLe3_iff _ _

theorem lexLe3_refl (a : Tri) : lexLe3 a a=true := by
  rw [lexLe3_iff]; omega

-- `lexLe3_trans`, `lexLe3_total`: from `ConvexUnfolding.Nets.Exterior.BodyFaces`.

theorem lexLe3_antisymm (a b : Tri) (h1 : lexLe3 a b=true) (h2 : lexLe3 b a=true) : a=b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  rw [lexLe3_iff] at h1 h2
  simp only at h1 h2
  simp only [Prod.mk.injEq]; omega

/-- Decide a comparison of two explicit triples by `omega`. -/
macro "lex_tac" : tactic =>
  `(tactic| first | rfl | (rw [Bool.eq_iff_iff, lexLe3_iff3, lexLe3_iff3]; constructor <;> intro _ <;> omega))

theorem lexLt3_irrefl (a : Tri) : lexLt3 a a=false := by simp [lexLt3, lexLe3_refl]

/-! ### Position in a sorted list = number of smaller elements -/

theorem idxOf_sorted {α : Type} [BEq α] [LawfulBEq α] (le : α → α → Bool)
    (hrefl : ∀ a, le a a=true) (hanti : ∀ a b, le a b=true → le b a=true → a=b) :
    ∀ (l : List α) (t : α), l.Pairwise (fun a b => le a b=true) → t∈l →
      l.idxOf t=l.countP (fun x => !le t x)
  | [], _, _, ht => absurd ht (by simp)
  | x::l, t, hp, ht => by
    rw [List.pairwise_cons] at hp
    rw [List.idxOf_cons, List.countP_cons]
    by_cases hx : x=t
    · subst hx
      simp only [beq_self_eq_true, ite_true, hrefl, Bool.not_true, Bool.false_eq_true, ite_false,
        Nat.add_zero]
      exact (List.countP_eq_zero.mpr (fun y hy => by simp [hp.1 y hy])).symm
    · have ht' : t∈l := by
        rcases List.mem_cons.mp ht with h|h
        · exact absurd h.symm hx
        · exact h
      have hxt : (x==t)=false := by simpa using hx
      have hnle : le t x=false := by
        apply Bool.eq_false_iff.mpr; intro h; exact hx (hanti x t (hp.1 t ht') h)
      rw [hxt, hnle, idxOf_sorted le hrefl hanti l t hp.2 ht']
      simp

theorem getD_mem {α : Type} (l : List α) (i : Nat) (d : α) (h : i<l.length) : l.getD i d∈l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

/-- **Rank = number of lexicographically smaller sorted triples.** -/
theorem actIdx_count (N f : Nat) (hf : f<(fullFaces N).length) :
    actIdx N f=((fullFaces N).map sortTri).countP
      (fun y => lexLt3 y (sortTri ((fullFaces N).getD f (0,0,0)))) := by
  have hmem : sortTri ((fullFaces N).getD f (0,0,0))∈sortedFaces N := by
    show _∈((fullFaces N).map sortTri).mergeSort lexLe3
    rw [List.mem_mergeSort]
    exact List.mem_map_of_mem (getD_mem _ _ _ hf)
  have hsort : (sortedFaces N).Pairwise (fun a b => lexLe3 a b=true) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => lexLe3_trans a b c h1 h2) lexLe3_total _
  show (sortedFaces N).idxOf _=_
  rw [idxOf_sorted lexLe3 lexLe3_refl lexLe3_antisymm _ _ hsort hmem]
  exact (List.mergeSort_perm _ _).countP_eq _

/-! ### Sorted triples of the fixed faces -/

theorem sh_eq_ite (N v : Nat) : sh N v=if v<285 then v else v+N := rfl

/-- Sorting commutes with the source shift. -/
theorem sortTri_sh (N : Nat) (t : Tri) : sortTri (mapLabels (sh N) t)=mapLabels (sh N) (sortTri t) := by
  obtain ⟨a, b, c⟩ := t
  simp only [mapLabels, sortTri, Prod.mk.injEq, sh_eq_ite]
  by_cases ha : a<285 <;> by_cases hb : b<285 <;> by_cases hc : c<285 <;>
    simp only [ha, hb, hc, ite_true, ite_false] <;>
    refine ⟨?_, ?_, ?_⟩ <;> split <;> omega

/-- The sorted triple of the fixed face `i` (local numbering) in the body with `N` sources. -/
def Tg (N i : Nat) : Tri :=
  if i=0 then (0,2,285) else if i=1 then (1,2,285) else if i=2 then (0,1,284+N)
  else mapLabels (sh N) (sortTri (F0 (i-3)))

theorem Tg_0 (N : Nat) : Tg N 0=(0,2,285) := rfl
theorem Tg_1 (N : Nat) : Tg N 1=(1,2,285) := rfl
theorem Tg_2 (N : Nat) : Tg N 2=(0,1,284+N) := rfl
theorem Tg_3 (N q : Nat) : Tg N (q+3)=mapLabels (sh N) (sortTri (F0 q)) := by
  simp only [Tg, Nat.add_sub_cancel]; rw [iteF (by omega), iteF (by omega), iteF (by omega)]

theorem fullFaces_src (N f : Nat) (hf : f≤2*N) :
    (fullFaces N).getD f (0,0,0)=ConvexUnfolding.SectionG.SourcePatchLabels.gen 2 285 N f := by
  have hl := srcFaces_length N
  rw [← srcFaces_getD N f hf]
  simp only [fullFaces, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega)]

theorem fullFaces_ext (N q : Nat) (hq : q<1797) :
    (fullFaces N).getD (q+(2*N+1)) (0,0,0)=mapLabels (sh N) (F0 q) := by
  have hl := srcFaces_length N
  have h0 := lengths_ok.2.2.1
  simp only [fullFaces, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), show q+(2*N+1)-(srcFaces N).length=q by omega]
  simp only [extFaces, List.getElem?_map, F0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show q<extFaces0.length by omega),
    Option.map_some, Option.getD_some]

/-- The sorted triple of fixed face `phiN N i` is `Tg N i`. -/
theorem tri_phiN (N i : Nat) (hN : 1≤N) (hi : i<1800) :
    sortTri ((fullFaces N).getD (phiN N i) (0,0,0))=Tg N i := by
  open ConvexUnfolding.SectionG.SourcePatchLabels in
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ 3≤i by omega) with rfl|rfl|rfl|h3
  · rw [phiN_zero, fullFaces_src N 0 (by omega), Tg_0]
    rw [show gen 2 285 N 0=(2,0,285) by simp [gen] <;> omega]; decide
  · rw [phiN_one, fullFaces_src N 1 (by omega), Tg_1]
    rw [show gen 2 285 N 1=(1,2,285) by simp [gen] <;> omega]; decide
  · rw [phiN_two, fullFaces_src N (2*N) (by omega), Tg_2]
    rw [show gen 2 285 N (2*N)=(0,1,284+N) by simp [gen] <;> omega]
    simp only [sortTri, Prod.mk.injEq]; omega
  · obtain ⟨q, rfl⟩ : ∃ q, i=q+3 := ⟨i-3, by omega⟩
    rw [phiN_add3, fullFaces_ext N q (by omega), Tg_3, sortTri_sh]

theorem phiN_lt_full (N i : Nat) (hi : i<1800) : phiN N i<(fullFaces N).length := by
  have := phiN_lt N i hi
  have hl : (fullFaces N).length=nFaces N := by
    simp [fullFaces, srcFaces_length, extFaces, lengths_ok.2.2.1, nFaces] <;> omega
  omega

theorem tg_mem (N i : Nat) (hN : 1≤N) (hi : i<1800) : Tg N i∈(fullFaces N).map sortTri := by
  rw [← tri_phiN N i hN hi]; exact List.mem_map_of_mem (getD_mem _ _ _ (phiN_lt_full N i hi))

theorem rank_count (N i : Nat) (hN : 1≤N) (hi : i<1800) :
    actIdx N (phiN N i)=((fullFaces N).map sortTri).countP (fun y => lexLt3 y (Tg N i)) := by
  rw [actIdx_count N _ (phiN_lt_full N i hi), tri_phiN N i hN hi]

/-! ### Comparison patterns -/

/-- Two pairs of numbers compare alike. -/
def Sm (x y x' y' : Nat) : Prop := (x<y ↔ x'<y') ∧ (x=y ↔ x'=y')

theorem lexLe3_congr {a b a' b' : Tri} (h1 : Sm a.1 b.1 a'.1 b'.1) (h2 : Sm a.2.1 b.2.1 a'.2.1 b'.2.1)
    (h3 : Sm a.2.2 b.2.2 a'.2.2 b'.2.2) : lexLe3 a b=lexLe3 a' b' := by
  apply Bool.eq_iff_iff.mpr
  rw [lexLe3_iff, lexLe3_iff, Nat.le_iff_lt_or_eq, Nat.le_iff_lt_or_eq, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem sm_of {x y x' y' : Nat} (h1 : x<y → x'<y') (h2 : x'<y' → x<y) (h3 : x=y → x'=y')
    (h4 : x'=y' → x=y) : Sm x y x' y' := ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

theorem sh_big (N v : Nat) (h : ¬v<285) : sh N v=v+N := by
  rw [sh_eq_ite]; simp [h]

theorem lexLe3_congr' {a1 a2 a3 b1 b2 b3 a1' a2' a3' b1' b2' b3' : Nat} (h1 : Sm a1 b1 a1' b1')
    (h2 : Sm a2 b2 a2' b2') (h3 : Sm a3 b3 a3' b3') :
    lexLe3 (a1, a2, a3) (b1, b2, b3)=lexLe3 (a1', a2', a3') (b1', b2', b3') := lexLe3_congr h1 h2 h3

theorem sm_refl (x y : Nat) : Sm x y x y := ⟨Iff.rfl, Iff.rfl⟩

theorem sm_symm {x y x' y' : Nat} (h : Sm x y x' y') : Sm y x y' x' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have : ¬x<y := by omega
    have : ¬x=y := by omega
    have : ¬x'<y' := fun h' => by omega
    have : ¬x'=y' := fun h' => by omega
    omega
  · have : ¬x'<y' := by omega
    have : ¬x'=y' := by omega
    have : ¬x<y := fun h' => by omega
    have : ¬x=y := fun h' => by omega
    omega
  · have := h2.mp h.symm; omega
  · have := h2.mpr h.symm; omega

/-- Case split on a shifted label. -/
theorem sh_cases (N u : Nat) (P : Nat → Prop) (h1 : u<285 → P u) (h2 : ¬u<285 → P (u+N)) : P (sh N u) := by
  by_cases hu : u<285
  · rw [sh_small hu]; exact h1 hu
  · rw [sh_big N u hu]; exact h2 hu

theorem sm_sh (N N' u v : Nat) : Sm (sh N u) (sh N v) (sh N' u) (sh N' v) := by
  apply sh_cases N u (fun a => Sm a (sh N v) (sh N' u) (sh N' v)) <;> intro hu <;>
  apply sh_cases N v (fun b => Sm _ b (sh N' u) (sh N' v)) <;> intro hv <;>
  apply sh_cases N' u (fun a => Sm _ _ a (sh N' v)) <;> intro hu' <;>
  apply sh_cases N' v (fun b => Sm _ _ _ b) <;> intro hv' <;>
  exact sm_of (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun h => by omega)

theorem sm_shc (N N' u c : Nat) (hN : 1≤N) (hN' : 1≤N') (hc : c≤285) : Sm (sh N u) c (sh N' u) c := by
  apply sh_cases N u (fun a => Sm a c (sh N' u) c) <;> intro hu <;>
  apply sh_cases N' u (fun a => Sm _ c a c) <;> intro hu' <;>
  exact sm_of (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun h => by omega)

theorem sm_shL (N N' u : Nat) (hN : 1≤N) (hN' : 1≤N') : Sm (sh N u) (284+N) (sh N' u) (284+N') := by
  apply sh_cases N u (fun a => Sm a (284+N) (sh N' u) (284+N')) <;> intro hu <;>
  apply sh_cases N' u (fun a => Sm _ _ a _) <;> intro hu' <;>
  exact sm_of (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun h => by omega)

/-- The steps `285 + j`, `286 + j` of the source fan (`j < N - 1`) compare with a shifted label
as `285`, `286` do at `N = 2`. -/
theorem sm_shj (M j u d : Nat) (hj : j<M) (hd1 : 285≤d) (hd2 : d≤286) :
    Sm (sh (M+1) u) (d+j) (sh 2 u) d := by
  apply sh_cases (M+1) u (fun a => Sm a (d+j) (sh 2 u) d) <;> intro hu <;>
  apply sh_cases 2 u (fun a => Sm _ _ a _) <;> intro hu' <;>
  exact sm_of (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun h => by omega)

/-- A shifted sorted triple, as a triple of shifted labels. -/
theorem shT (N : Nat) (s : Tri) : mapLabels (sh N) s=(sh N s.1, sh N s.2.1, sh N s.2.2) := rfl

/-! ### `N`-independence of all comparisons except the source fan -/

/-- Comparing a shifted source-free triple with a fixed face does not depend on `N ≥ 1`. -/
theorem ext_cmp_indep (N N' i : Nat) (hN : 1≤N) (hN' : 1≤N') (s : Tri) :
    lexLt3 (mapLabels (sh N) s) (Tg N i)=lexLt3 (mapLabels (sh N') s) (Tg N' i) := by
  unfold lexLt3
  congr 1
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ 3≤i by omega) with rfl|rfl|rfl|h3
  all_goals (try obtain ⟨q, rfl⟩ : ∃ q, i=q+3 := ⟨i-3, by omega⟩)
  all_goals (simp only [Tg_0, Tg_1, Tg_2, Tg_3, shT]; apply lexLe3_congr')
  all_goals first
    | exact sm_sh _ _ _ _
    | exact sm_symm (sm_shc _ _ _ _ hN hN' (by decide))
    | exact sm_symm (sm_shL _ _ _ hN hN')

/-- The lexicographic order of two fixed faces does not depend on `N ≥ 1`. -/
theorem tg_cmp_indep (N N' a b : Nat) (hN : 1≤N) (hN' : 1≤N') :
    lexLe3 (Tg N a) (Tg N b)=lexLe3 (Tg N' a) (Tg N' b) := by
  rcases (show a=0 ∨ a=1 ∨ a=2 ∨ 3≤a by omega) with rfl|rfl|rfl|ha <;>
  rcases (show b=0 ∨ b=1 ∨ b=2 ∨ 3≤b by omega) with rfl|rfl|rfl|hb
  all_goals (try (simp only [Tg_0, Tg_1, Tg_2]; done))
  all_goals (try (simp only [Tg_0, Tg_1, Tg_2]; lex_tac; done))
  all_goals (try obtain ⟨q, rfl⟩ : ∃ q, a=q+3 := ⟨a-3, by omega⟩)
  all_goals (try obtain ⟨q', rfl⟩ : ∃ q, b=q+3 := ⟨b-3, by omega⟩)
  all_goals (simp only [Tg_0, Tg_1, Tg_2, Tg_3, shT]; apply lexLe3_congr')
  all_goals first
    | exact sm_refl _ _
    | exact sm_sh _ _ _ _
    | exact sm_shc _ _ _ _ hN hN' (by decide)
    | exact sm_symm (sm_shc _ _ _ _ hN hN' (by decide))
    | exact sm_shL _ _ _ hN hN'
    | exact sm_symm (sm_shL _ _ _ hN hN')

/-! ### The source fan -/

theorem labels_cnt (T : Tri) (b0 b1 : Bool) : ∀ (n p : Nat), 1≤p →
    (∀ j, j<n → lexLt3 (0,p+j,p+j+1) T=b0 ∧ lexLt3 (1,p+j,p+j+1) T=b1) →
    ((SectionD.SourceRows.labels p (p+1) n).map sortTri).countP (fun y => lexLt3 y T)=
      n*((if b0 then 1 else 0)+(if b1 then 1 else 0))+(if lexLt3 (0,1,p+n) T then 1 else 0)
  | 0, p, hp, _ => by
    have e : sortTri (0,1,p)=(0,1,p) := by simp only [sortTri, Prod.mk.injEq]; omega
    simp only [SectionD.SourceRows.labels, List.map_cons, List.map_nil, e, List.countP_cons,
      List.countP_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  | n+1, p, hp, h => by
    have e1 : sortTri (p,0,p+1)=(0,p,p+1) := by simp only [sortTri, Prod.mk.injEq]; omega
    have e2 : sortTri (1,p,p+1)=(1,p,p+1) := by simp only [sortTri, Prod.mk.injEq]; omega
    have ih := labels_cnt T b0 b1 n (p+1) (by omega) (fun j hj => by
      have := h (j+1) (by omega)
      rw [show p+(j+1)=p+1+j by omega] at this
      exact this)
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [SectionD.SourceRows.labels, List.map_cons, e1, e2, List.countP_cons]
    rw [ih, h0.1, h0.2, show p+1+n=p+(n+1) by omega]
    cases b0 <;> cases b1 <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

/-- The contribution of one step of the source fan, read off at `N = 2`. -/
def kOf (i : Nat) : Nat :=
  (if lexLt3 (0,285,286) (Tg 2 i) then 1 else 0)+(if lexLt3 (1,285,286) (Tg 2 i) then 1 else 0)

theorem kOf_le (i : Nat) : kOf i≤2 := by
  unfold kOf; split <;> split <;> omega

theorem src_step (M i j c : Nat) (hj : j<M) (hc : c≤1) :
    lexLt3 (c,285+j,285+j+1) (Tg (M+1) i)=lexLt3 (c,285,286) (Tg 2 i) := by
  unfold lexLt3
  congr 1
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ 3≤i by omega) with rfl|rfl|rfl|h3
  · simp only [Tg_0]; lex_tac
  · simp only [Tg_1]; lex_tac
  · simp only [Tg_2]; lex_tac
  · obtain ⟨q, rfl⟩ : ∃ q, i=q+3 := ⟨i-3, by omega⟩
    simp only [Tg_3, shT]
    apply lexLe3_congr'
    · exact sm_shc _ _ _ _ (by omega) (by omega) (by omega)
    · exact sm_shj M j _ 285 hj (by omega) (by omega)
    · rw [show 285+j+1=286+j by omega]; exact sm_shj M j _ 286 hj (by omega) (by omega)

theorem src_bnd (N i : Nat) (hN : 1≤N) (C : Tri) (hC : C=(0,2,285) ∨ C=(1,2,285)) :
    lexLt3 C (Tg N i)=lexLt3 C (Tg 1 i) := by
  unfold lexLt3
  congr 1
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ 3≤i by omega) with rfl|rfl|rfl|h3
  · simp only [Tg_0]
  · simp only [Tg_1]
  · simp only [Tg_2]; rcases hC with rfl|rfl <;> lex_tac
  · obtain ⟨q, rfl⟩ : ∃ q, i=q+3 := ⟨i-3, by omega⟩
    simp only [Tg_3, shT]
    rcases hC with rfl|rfl <;> apply lexLe3_congr' <;> exact sm_shc _ _ _ _ hN (by omega) (by decide)

theorem src_last (N i : Nat) (hN : 1≤N) :
    lexLt3 (0,1,284+N) (Tg N i)=lexLt3 (0,1,284+1) (Tg 1 i) := by
  unfold lexLt3
  congr 1
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ 3≤i by omega) with rfl|rfl|rfl|h3
  · simp only [Tg_0]; lex_tac
  · simp only [Tg_1]; lex_tac
  · simp only [Tg_2]; rw [lexLe3_refl, lexLe3_refl]
  · obtain ⟨q, rfl⟩ : ∃ q, i=q+3 := ⟨i-3, by omega⟩
    simp only [Tg_3, shT]
    apply lexLe3_congr'
    · exact sm_shc _ _ _ _ hN (by omega) (by decide)
    · exact sm_shc _ _ _ _ hN (by omega) (by decide)
    · exact sm_shL _ _ _ hN (by omega)

/-- Number of source faces below the fixed face `i`, for `N = M + 1`. -/
theorem src_count (M i : Nat) :
    ((srcFaces (M+1)).map sortTri).countP (fun y => lexLt3 y (Tg (M+1) i))=
      (if lexLt3 (0,2,285) (Tg 1 i) then 1 else 0)+(if lexLt3 (1,2,285) (Tg 1 i) then 1 else 0)+
        M*kOf i+(if lexLt3 (0,1,284+1) (Tg 1 i) then 1 else 0) := by
  have hl := labels_cnt (Tg (M+1) i) (lexLt3 (0,285,286) (Tg 2 i)) (lexLt3 (1,285,286) (Tg 2 i)) M 285
    (by omega) (fun j hj => ⟨src_step M i j 0 hj (by omega), src_step M i j 1 hj (by omega)⟩)
  have e1 : sortTri (2,0,285)=(0,2,285) := by decide
  have e2 : sortTri (1,2,285)=(1,2,285) := by decide
  simp only [srcFaces, SectionD.SourceRows.labels, List.map_cons, e1, e2, List.countP_cons]
  rw [hl, src_bnd (M+1) i (by omega) _ (Or.inl rfl), src_bnd (M+1) i (by omega) _ (Or.inr rfl),
    show 285+M=284+(M+1) by omega, src_last (M+1) i (by omega)]
  unfold kOf
  omega

/-- Number of source-free faces below the fixed face `i`: independent of `N ≥ 1`. -/
theorem ext_count (N i : Nat) (hN : 1≤N) :
    ((extFaces N).map sortTri).countP (fun y => lexLt3 y (Tg N i))=
      ((extFaces 1).map sortTri).countP (fun y => lexLt3 y (Tg 1 i)) := by
  simp only [extFaces, List.map_map, List.countP_map]
  apply List.countP_congr
  intro t _
  simp only [Function.comp, sortTri_sh]
  rw [ext_cmp_indep N 1 i hN (by omega)]

/-! ### The closed form -/

/-- `N`-free constant part of the rank. -/
def cOf (i : Nat) : Nat := actIdx 1 (phiN 1 i)

theorem rank_decomp (M i : Nat) (hi : i<1800) :
    actIdx (M+1) (phiN (M+1) i)=
      ((if lexLt3 (0,2,285) (Tg 1 i) then 1 else 0)+(if lexLt3 (1,2,285) (Tg 1 i) then 1 else 0)+
        (if lexLt3 (0,1,284+1) (Tg 1 i) then 1 else 0)+
        ((extFaces 1).map sortTri).countP (fun y => lexLt3 y (Tg 1 i)))+M*kOf i := by
  rw [rank_count (M+1) i (by omega) hi]
  simp only [fullFaces, List.map_append, List.countP_append]
  rw [src_count M i, ext_count (M+1) i (by omega)]
  omega

/-- **Rank table in closed form**: for every fixed face `i < 1800` and every `N ≥ 1`. -/
theorem rank_closed (N i : Nat) (hN : 1≤N) (hi : i<1800) : actIdx N (phiN N i)=cOf i+kOf i*(N-1) := by
  obtain ⟨M, rfl⟩ : ∃ M, N=M+1 := ⟨N-1, by omega⟩
  have h0 := rank_decomp 0 i hi
  unfold cOf
  rw [rank_decomp M i hi, h0, Nat.add_sub_cancel, Nat.mul_comm (kOf i) M, Nat.zero_mul]
  simp only [Nat.add_zero]

/-! ### The order of the ranks does not depend on `N` -/

theorem countP_lt {α : Type} (p q : α → Bool) : ∀ (l : List α), (∀ x, x∈l → p x=true → q x=true) →
    (∃ x, x∈l ∧ q x=true ∧ p x=false) → l.countP p<l.countP q
  | [], _, ⟨_, hx, _⟩ => absurd hx (by simp)
  | y::l, h, ⟨x, hx, hq, hp⟩ => by
    rw [List.countP_cons, List.countP_cons]
    have hmono : l.countP p≤l.countP q := List.countP_mono_left (fun z hz hpz => h z (by simp [hz]) hpz)
    have hy : p y=true → q y=true := h y (by simp)
    rcases List.mem_cons.mp hx with rfl|hx'
    · rw [hq, hp]; simp only [ite_true, Bool.false_eq_true, ite_false]; omega
    · have := countP_lt p q l (fun z hz hpz => h z (by simp [hz]) hpz) ⟨x, hx', hq, hp⟩
      cases hpy : p y
      · cases q y <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> omega
      · rw [hy hpy]; simp only [ite_true]; omega

/-- Rank order = lexicographic order of the sorted triples. -/
theorem rank_le_iff (N a b : Nat) (hN : 1≤N) (ha : a<1800) (hb : b<1800) :
    actIdx N (phiN N a)≤actIdx N (phiN N b) ↔ lexLe3 (Tg N a) (Tg N b)=true := by
  rw [rank_count N a hN ha, rank_count N b hN hb]
  constructor
  · intro hle
    apply Classical.byContradiction
    intro hn
    have hba : lexLe3 (Tg N b) (Tg N a)=true := by
      have := lexLe3_total (Tg N a) (Tg N b); simp only [Bool.or_eq_true] at this
      rcases this with h|h
      · exact absurd h hn
      · exact h
    have hlt := countP_lt (fun y => lexLt3 y (Tg N b)) (fun y => lexLt3 y (Tg N a)) _
      (fun y _ hy => by
        simp only [lexLt3, Bool.not_eq_true'] at hy ⊢
        apply Bool.eq_false_iff.mpr; intro h'
        have := lexLe3_trans _ _ _ hba h'; rw [this] at hy; exact Bool.noConfusion hy)
      ⟨Tg N b, tg_mem N b hN hb, by simp only [lexLt3]; rw [Bool.eq_false_iff.mpr hn]; rfl,
        lexLt3_irrefl _⟩
    omega
  · intro hab
    apply List.countP_mono_left
    intro y _ hy
    simp only [lexLt3, Bool.not_eq_true'] at hy ⊢
    apply Bool.eq_false_iff.mpr; intro h'
    have := lexLe3_trans _ _ _ hab h'; rw [this] at hy; exact Bool.noConfusion hy

/-- **The comparison of two fixed-face ranks does not depend on `N ≥ 1`.** -/
theorem rank_le_indep (N a b : Nat) (hN : 1≤N) (ha : a<1800) (hb : b<1800) :
    decide (actIdx N (phiN N a)≤actIdx N (phiN N b))=decide (cOf a≤cOf b) := by
  have h1 := rank_le_iff N a b hN ha hb
  have h2 := rank_le_iff 1 a b (by omega) ha hb
  rw [tg_cmp_indep N 1 a b hN (by omega)] at h1
  exact decide_eq_decide.mpr (h1.trans h2.symm)

end ConvexUnfolding.SectionI.Ext
