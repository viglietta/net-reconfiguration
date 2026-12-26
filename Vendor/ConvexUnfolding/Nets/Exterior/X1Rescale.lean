module

public import ConvexUnfolding.Nets.Exterior.CrossAssembly

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# X1 modelling point: Python's integer rescaling in `classify_pair` is harmless

Python `classify_pair` evaluates the box gaps on the integer
points `D·p` (`integer_points`, `common_denominator = D`) and every axis gap as
`min(sign·det(ie, y−x) for x in ia for y in ib) / D²` with integer edge `ie`, while the axis
directions and contact rows use the rational triangles. `classifyPairScaled D` transcribes this;
`classifyPairScaled_eq` proves it equals the rational `classifyPair` for every `D > 0`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh (iteT iteF)

/-- Python `classify_pair` with the integer rescaling by `D`. -/
def classifyPairScaled (D : Rat) (aa bb : List Q2) : Contact :=
  let ia := aa.map (scale2 D)
  let ib := bb.map (scale2 D)
  let boxGap := fun (c : Q2 → Rat) =>
    max (minL (ib.map c)-maxL (ia.map c)) (minL (ia.map c)-maxL (ib.map c))
  if 0<boxGap Prod.fst ∨ 0<boxGap Prod.snd then .disjoint else
  let cand := [(aa, ia), (bb, ib)].flatMap (fun t => [0,1,2].flatMap (fun k => [(-1 : Rat), 1].map (fun sg =>
    let ed := sub2 (t.1.getD ((k+1)%3) (0,0)) (t.1.getD k (0,0))
    let ie := sub2 (t.2.getD ((k+1)%3) (0,0)) (t.2.getD k (0,0))
    (scale2 sg ed, minL (ia.flatMap (fun x => ib.map (fun y => sg*det2 ie (sub2 y x))))/(D*D)))))
  if cand.any (fun c => decide (0<c.2)) then .disjoint else
  let axes := (cand.filter (fun c => decide (c.2=0))).map Prod.fst
  if axes.isEmpty then .overlap else
  let vs := interVerts aa bb
  let common := (aa.filter (fun p => bb.contains p)).eraseDups
  if vs.length=1 then
    let p := vs.headD (0,0)
    if common.contains p then .point (axes.map (fun q => (aa.idxOf p, bb.idxOf p, q))) else .unexpected
  else if 2≤vs.length then
    let p := minQ2 vs
    let r := maxQ2 vs
    if common.length=2 ∧ common.contains p ∧ common.contains r ∧ vs.all (fun z => decide (det2 (sub2 r p) (sub2 z p)=0)) then
      match axes.find? (fun q => decide (det2 q (sub2 r p)=0)) with
      | some q => .edge [(aa.idxOf p, bb.idxOf p, q), (aa.idxOf r, bb.idxOf r, q)]
      | none => .unexpected
    else .unexpected
  else .unexpected

theorem le_scale_iff (c a b : Rat) (hpos : 0<c) : c*a≤c*b ↔ a≤b := by
  constructor
  · intro h'
    rcases Rat.le_total (a:=a) (b:=b) with h1|h1
    · exact h1
    · by_cases e : b=a
      · rw [e]; exact Rat.le_refl
      · exact absurd h' (Rat.not_le.mpr (Rat.mul_lt_mul_of_pos_left (Rat.lt_of_le_of_ne h1 e) hpos))
  · intro h'; exact Rat.mul_le_mul_of_nonneg_left h' (Rat.le_of_lt hpos)

theorem min_scale (c a b : Rat) (hpos : 0<c) : min (c*a) (c*b)=c*min a b := by
  rw [Rat.min_def, Rat.min_def]
  by_cases h1 : a≤b
  · rw [iteT ((le_scale_iff c a b hpos).mpr h1), iteT h1]
  · rw [iteF (fun h' => h1 ((le_scale_iff c a b hpos).mp h')), iteF h1]

theorem max_scale (c a b : Rat) (hpos : 0<c) : max (c*a) (c*b)=c*max a b := by
  rw [Rat.max_def, Rat.max_def]
  by_cases h1 : a≤b
  · rw [iteT ((le_scale_iff c a b hpos).mpr h1), iteT h1]
  · rw [iteF (fun h' => h1 ((le_scale_iff c a b hpos).mp h')), iteF h1]

theorem foldl_min_scale (c : Rat) (hpos : 0<c) : ∀ (l : List Rat) (a : Rat),
    (l.map (fun x => c*x)).foldl min (c*a)=c*l.foldl min a
  | [], _ => rfl
  | x::l, a => by simp only [List.map_cons, List.foldl_cons]; rw [min_scale c a x hpos, foldl_min_scale c hpos l]

theorem foldl_max_scale (c : Rat) (hpos : 0<c) : ∀ (l : List Rat) (a : Rat),
    (l.map (fun x => c*x)).foldl max (c*a)=c*l.foldl max a
  | [], _ => rfl
  | x::l, a => by simp only [List.map_cons, List.foldl_cons]; rw [max_scale c a x hpos, foldl_max_scale c hpos l]

theorem minL_scale (c : Rat) (hpos : 0<c) (l : List Rat) : minL (l.map (fun x => c*x))=c*minL l := by
  cases l with
  | nil => simp [minL]
  | cons x l =>
    simp only [minL, List.map_cons, List.headD_cons, List.foldl_cons]
    rw [min_scale c x x hpos]; exact foldl_min_scale c hpos l _

theorem maxL_scale (c : Rat) (hpos : 0<c) (l : List Rat) : maxL (l.map (fun x => c*x))=c*maxL l := by
  cases l with
  | nil => simp [maxL]
  | cons x l =>
    simp only [maxL, List.map_cons, List.headD_cons, List.foldl_cons]
    rw [max_scale c x x hpos]; exact foldl_max_scale c hpos l _

theorem flatMap_congr'' {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x, x∈l → f x=g x) →
    l.flatMap f=l.flatMap g
  | [], _ => rfl
  | x::l, h => by
    simp only [List.flatMap_cons]
    rw [h x (by simp), flatMap_congr'' (fun y hy => h y (by simp [hy]))]

theorem pos_scale_iff (c g : Rat) (hpos : 0<c) : 0<c*g ↔ 0<g := Rat.mul_pos_iff_of_pos_left hpos

theorem getD_scale (D : Rat) (t : List Q2) (i : Nat) : (t.map (scale2 D)).getD i (0,0)=scale2 D (t.getD i (0,0)) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases t[i]? <;> simp [scale2]

/-- **Integer rescaling is harmless**: for every `D > 0` (Python's `common_denominator ≥ 1`),
the rescaled classification equals the rational one used by `x1Of`. -/
theorem classifyPairScaled_eq (D : Rat) (hD : 0<D) (aa bb : List Q2) :
    classifyPairScaled D aa bb=classifyPair aa bb := by
  have hDD : 0<D*D := Rat.mul_pos hD hD
  have hDDne : D*D≠0 := fun e => by rw [e] at hDD; exact Rat.lt_irrefl hDD
  have hbox : ∀ (c : Q2 → Rat), (c=Prod.fst ∨ c=Prod.snd) →
      max (minL ((bb.map (scale2 D)).map c)-maxL ((aa.map (scale2 D)).map c))
        (minL ((aa.map (scale2 D)).map c)-maxL ((bb.map (scale2 D)).map c))=
      D*max (minL (bb.map c)-maxL (aa.map c)) (minL (aa.map c)-maxL (bb.map c)) := by
    intro c hc
    have hm : ∀ t : List Q2, (t.map (scale2 D)).map c=(t.map c).map (fun x => D*x) := by
      intro t; rw [List.map_map, List.map_map]
      apply List.map_congr_left; intro p _
      rcases hc with rfl|rfl <;> rfl
    rw [hm, hm, minL_scale D hD, maxL_scale D hD, minL_scale D hD, maxL_scale D hD,
      show D*minL (bb.map c)-D*maxL (aa.map c)=D*(minL (bb.map c)-maxL (aa.map c)) by grind,
      show D*minL (aa.map c)-D*maxL (bb.map c)=D*(minL (aa.map c)-maxL (bb.map c)) by grind,
      max_scale D _ _ hD]
  have hgap : ∀ (sg : Rat) (ed : Q2), minL ((aa.map (scale2 D)).flatMap (fun x => (bb.map (scale2 D)).map
      (fun y => sg*det2 (scale2 D ed) (sub2 y x))))/(D*D)=minL (aa.flatMap (fun x => bb.map (fun y => sg*det2 ed (sub2 y x)))) := by
    intro sg ed
    have : (aa.map (scale2 D)).flatMap (fun x => (bb.map (scale2 D)).map (fun y => sg*det2 (scale2 D ed) (sub2 y x)))=
        (aa.flatMap (fun x => bb.map (fun y => sg*det2 ed (sub2 y x)))).map (fun v => (D*D)*v) := by
      rw [List.flatMap_map, List.map_flatMap]
      apply flatMap_congr''; intro x _
      rw [List.map_map, List.map_map]
      apply List.map_congr_left; intro y _
      simp only [Function.comp, det2, sub2, scale2]
      grind
    rw [this, minL_scale (D*D) hDD, Rat.mul_comm]
    exact Rat.mul_div_cancel hDDne
  have hed : ∀ (t : List Q2) (k : Nat), sub2 ((t.map (scale2 D)).getD ((k+1)%3) (0,0)) ((t.map (scale2 D)).getD k (0,0))=
      scale2 D (sub2 (t.getD ((k+1)%3) (0,0)) (t.getD k (0,0))) := by
    intro t k; rw [getD_scale, getD_scale]; simp only [sub2, scale2]; grind
  unfold classifyPairScaled classifyPair
  simp only
  have hb1 := hbox Prod.fst (Or.inl rfl)
  have hb2 := hbox Prod.snd (Or.inr rfl)
  simp only [hb1, hb2, pos_scale_iff D _ hD, List.flatMap_cons, List.flatMap_nil, List.append_nil, hed, hgap]
  rfl

end ConvexUnfolding.SectionI.Ext
