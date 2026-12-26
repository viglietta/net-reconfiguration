import Bridge.EmitMoment

namespace Bridge.Emit
open Complexity SingleCut ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open SectionC.DyadicBounds SectionC.SourcePlacement SectionC.SourceReferenceGradients
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList dropWord dropWord_polyTime dropWord_spec)
open SectionI.Reg (ratWord mapWith_spec)

def increment (p : Nat) (z : Rat) (a x : Sample) (xs : List Sample) : Rat :=
  (1/x.1 - 1/a.1)*(z*Chain.c p (x::xs))

def rates (p : Nat) (z : Rat) (a : Sample) : List Sample → List Rat
  | [] => []
  | x::xs => increment p z a x xs :: rates p z x xs

theorem rates_congr (p : Nat) (z : Rat) (a b : Sample) (xs : List Sample) (h : a.1 = b.1) :
    rates p z a xs = rates p z b xs := by
  cases xs <;> simp only [rates,increment,h]

theorem lift_normal (a : Sample) (y u : Rat) (hy : y ≠ 0) :
    (Chain.lift a y u).2 = y * (a.2/a.1 + (1/y - 1/a.1)*u) := by
  have e := Rat.div_mul_cancel (a:=1) hy
  simp only [Chain.lift,Rat.div_def] at e ⊢
  grind

def pointAt (h : Rat) (xs : List Sample) (rs : List Rat) (i : Nat) : Sample :=
  let y := ((xs.drop i).headD (0,0)).1
  (y, y * (h + (rs.take (i+1)).sum))

theorem draw_formula (p : Nat) (z : Rat) (a : Sample) (xs : List Sample)
    (hn : ∀ x ∈ xs, x.1 ≠ 0) :
    Chain.draw p z a xs =
      (List.range xs.length).map (pointAt (a.2/a.1) xs (rates p z a xs)) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    let b := Chain.lift a x.1 (z*Chain.c p (x::xs))
    have hx := hn x (by simp)
    have hb : b.2 = x.1 * (a.2/a.1 + increment p z a x xs) := lift_normal _ _ _ hx
    have hy : b.1 = x.1 := rfl
    have slope : b.2/b.1 = a.2/a.1 + increment p z a x xs := by
      rw [hy,hb,Rat.mul_comm,Rat.mul_div_cancel hx]
    change b :: Chain.draw p z b xs = _
    rw [ih b (fun u hu => hn _ (List.mem_cons_of_mem _ hu)),slope,rates_congr p z b x xs hy,
      List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,rates]
    congr 1
    · apply Prod.ext
      · exact hy
      · simpa only [pointAt,List.drop_zero,List.headD_cons,List.take_succ_cons,List.take_zero,
          List.sum_cons,List.sum_nil,Rat.add_zero] using hb
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp_def,pointAt,List.drop_succ_cons,List.take_succ_cons,
        List.sum_cons,Rat.add_assoc]

end Bridge.Emit
