import Bridge.EmitRates

namespace Bridge.Emit
open Complexity SingleCut ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open SectionC.DyadicBounds SectionC.SourcePlacement SectionC.SourceReferenceGradients
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList dropWord dropWord_polyTime dropWord_spec)
open SectionI.Reg (ratWord mapWith_spec)

def slope (xs i : Word) :=
  Q.sub (Q.sum xs) (Q.sum (dropWord (pairWords xs ([true] ++ i))))

theorem slope_poly {f g : Word → Word} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => slope (f w) (g w)) :=
  Q.sub_poly (polyTime_comp (g:=Q.sum) Q.sum_poly hf)
    (polyTime_comp (g:=Q.sum) Q.sum_poly (polyTime_comp (g:=dropWord) dropWord_polyTime
      (pair_poly hf (cat_poly (const_poly [true]) hg))))

theorem slope_spec (rs : List Rat) (i : Nat) :
    slope (Q.rationals rs) (ones i) = ratWord (rs.take (i+1)).sum := by
  have eq : dropWord (pairWords (Q.rationals rs) ([true] ++ ones i)) =
      Q.rationals (rs.drop (i+1)) := by
    rw [Q.rationals,dropWord_spec,List.length_append,ones_length,Q.rationals,List.map_drop]
    rw [show ([true] : Word).length + i = i+1 by simp [Nat.one_add]]
  rw [slope,eq,Q.sum_spec,Q.sum_spec,Q.sub_spec]
  have e := congrArg List.sum (List.take_append_drop (i+1) rs)
  rw [List.sum_append] at e
  congr 1
  grind

def heightAt (w : Word) :=
  let ctx := firstWord w
  let i := secondWord w
  let y := firstY (dropWord (pairWords (firstWord ctx) i))
  pairWords y (Q.mul y (slope (secondWord ctx) i))

theorem heightAt_poly : PolyTime heightAt := by
  have hy := polyTime_comp (g:=firstY) firstY_poly (polyTime_comp (g:=dropWord) dropWord_polyTime
    (pair_poly (polyTime_comp firstWord_polyTime firstWord_polyTime) secondWord_polyTime))
  exact pair_poly hy (Q.mul_poly hy
    (slope_poly (polyTime_comp secondWord_polyTime firstWord_polyTime) secondWord_polyTime))

theorem heightAt_spec (xs : List Sample) (rs : List Rat) (i : Nat) (hi : i < xs.length) :
    heightAt (pairWords (pairWords (samples xs) (Q.rationals rs)) (ones i)) =
      sample (pointAt 0 xs rs i) := by
  simp only [heightAt,firstWord_pair,secondWord_pair,slope_spec,drop_samples,pointAt,Rat.zero_add]
  cases e : xs.drop i with
  | nil => rw [List.drop_eq_nil_iff] at e; omega
  | cons x ys =>
    rw [firstY_spec,Q.mul_spec]
    rfl

def heights (xs rs : Word) :=
  across heightAt (fun _ => pairWords xs rs) indices xs

theorem heights_poly {f g : Word → Word} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => heights (f w) (g w)) :=
  across_poly heightAt_poly (pair_poly hf hg) (polyTime_comp (g:=indices) indices_poly hf)

theorem heights_spec (xs : List Sample) (rs : List Rat) :
    heights (samples xs) (Q.rationals rs) =
      samples ((List.range xs.length).map (pointAt 0 xs rs)) := by
  have ix : indices (samples xs) = encodeList ((List.range xs.length).map ones) := by
    rw [samples,indices_spec,List.length_map]
  rw [heights,across,ix,mapWith_spec]
  simp only [samples,List.map_map]
  apply congrArg encodeList
  apply List.map_congr_left
  intro i hi
  exact heightAt_spec xs rs i (List.mem_range.mp hi)

def draw (p z xs : Word) :=
  heights xs (increments p z (sample (rootY,0)) xs)

theorem draw_poly {f g h : Word → Word} (hf : PolyTime f) (hg : PolyTime g) (hh : PolyTime h) :
    PolyTime (fun w => draw (f w) (g w) (h w)) :=
  heights_poly hh (increments_poly hf hg (const_poly _) hh)

theorem draw_spec (p : Word) (z : Rat) (xs : List Sample) (hn : ∀ x ∈ xs, x.1 ≠ 0) :
    draw p (ratWord z) (samples xs) = samples (Chain.draw p.length z (rootY,0) xs) := by
  rw [draw,increments_spec,heights_spec,draw_formula _ _ _ _ hn]
  simp only [Rat.div_def,Rat.zero_mul]

end Bridge.Emit
