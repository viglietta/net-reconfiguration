module

public import ConvexUnfolding.Nets.Canonical.WMovingAxis
public import ConvexUnfolding.Nets.PropW.FieldRun

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Admissible horizontal and vertical axes on all W faces

In the inherited integer units, translating by one coordinate unit has
barycentric mass at most one on every A and B face. Each direction can
thus be carried from any corner without exceeding `AdmW 4`, in either
orientation. The same carried edge applies to all nine comparisons.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.TheoremT

noncomputable section

def wRawTriangle (fc : Nat → Tri3) (f : Nat) : Triangle Rat := ⟨cpt fc f 0,cpt fc f 1,cpt fc f 2⟩

def wCoordDirection (y rev : Bool) : Point Rat :=
  let c : Rat := if rev then -1 else 1
  if y then (0,c) else (c,0)

def wBasisShift (t : Triangle Rat) (q : Point Rat) : Rat × Rat × Rat :=
  let u := sub t.b t.a
  let d := sub t.c t.a
  let β := pdet q d/pdet u d
  let γ := pdet u q/pdet u d
  (-β-γ,β,γ)

def wShiftWeight (i : Fin 3) (v : Rat × Rat × Rat) : Rat × Rat × Rat :=
  let a := wVertexWeight i
  (a.1+v.1,a.2.1+v.2.1,a.2.2+v.2.2)

theorem w_carry_shift (t : Triangle Rat) (i : Fin 3) (v : Rat × Rat × Rat) :
    sub (carry t (wShiftWeight i v)) (carry t (wVertexWeight i))=carry t v := by
  unfold wShiftWeight carry combination sub
  apply Prod.ext <;> simp only [] <;> grind

theorem w_shift_admissible (i : Fin 3) (v : Rat × Rat × Rat)
    (hs : v.1+v.2.1+v.2.2=0) (hm : bmass v≤1) : AdmW 4 (wShiftWeight i v) := by
  obtain ⟨h0,h1⟩ := w_vertex_admissible i
  have h1' : bmass (wVertexWeight i)=1 := by rcases fin3_cases i with rfl|rfl|rfl <;> decide +kernel
  have ha := abs_add_le (wVertexWeight i).1 v.1
  have hb := abs_add_le (wVertexWeight i).2.1 v.2.1
  have hc := abs_add_le (wVertexWeight i).2.2 v.2.2
  unfold Bary at h0
  unfold bmass at h1' hm
  constructor
  · unfold Bary wShiftWeight; grind
  · unfold bmass wShiftWeight; grind

def wBasisBudget (t : Triangle Rat) (q : Point Rat) : Prop :=
  let u := sub t.b t.a
  let v := sub t.c t.a
  let d := pdet u v
  0<d ∧ -d≤4*pdet q v ∧ 4*pdet q v≤d ∧ -d≤4*pdet u q ∧ 4*pdet u q≤d

instance (t : Triangle Rat) (q : Point Rat) : Decidable (wBasisBudget t q) := by
  unfold wBasisBudget; infer_instance

private theorem w_quarter (u d : Rat) (hd : 0<d) (h0 : -d≤4*u) (h1 : 4*u≤d) :
    -(1/4:Rat)≤u/d ∧ u/d≤(1/4:Rat) := by
  have he := Rat.div_mul_cancel (a:=u) (Rat.ne_of_gt hd)
  constructor
  · by_cases h : -(1/4:Rat)≤u/d
    · exact h
    · have hlt : u/d< -(1/4:Rat) := by grind
      have hs := Rat.mul_lt_mul_of_pos_right hlt hd
      grind
  · by_cases h : u/d≤(1/4:Rat)
    · exact h
    · have hlt : (1/4:Rat)<u/d := by grind
      have hs := Rat.mul_lt_mul_of_pos_right hlt hd
      grind

private theorem w_cancel_scale (a b d : Rat) (h : a*d=b*d) (hd : d≠0) : a=b := by
  have h0 : (a-b)*d=0 := by grind
  have h1 := (Rat.mul_eq_zero.mp h0).resolve_right hd
  grind

theorem w_basis_sound (t : Triangle Rat) (q : Point Rat) (h : wBasisBudget t q) :
    let v := wBasisShift t q
    v.1+v.2.1+v.2.2=0 ∧ bmass v≤1 ∧ carry t v=q := by
  intro V
  let u := sub t.b t.a
  let v := sub t.c t.a
  let d := pdet u v
  let y := pdet q v/d
  let z := pdet u q/d
  obtain ⟨hD,h0,h1,h2,h3⟩ := h
  have hy := w_quarter (pdet q v) d hD h0 h1
  have hz := w_quarter (pdet u q) d hD h2 h3
  have ha : y.abs≤1/4 := abs_le_of _ _ hy.1 hy.2
  have hb : z.abs≤1/4 := abs_le_of _ _ hz.1 hz.2
  have hab : (-y-z).abs≤1/2 := abs_le_of _ _ (by grind) (by grind)
  have hy' : y*d=pdet q v := Rat.div_mul_cancel (Rat.ne_of_gt hD)
  have hz' : z*d=pdet u q := Rat.div_mul_cancel (Rat.ne_of_gt hD)
  change (-y-z)+y+z=0 ∧ (-y-z).abs+y.abs+z.abs≤1 ∧ combination t (-y-z) y z=q
  refine ⟨by grind,by grind,?_⟩
  apply Prod.ext <;> apply w_cancel_scale _ _ d _ (Rat.ne_of_gt hD)
  all_goals unfold combination
  all_goals simp only [d,u,v,pdet,sub] at hy' hz' ⊢
  all_goals grind

def wCoordinateCheck (fc : Nat → Tri3) (f : Nat) : Bool :=
  ([false,true] : List Bool).all fun vertical => ([false,true] : List Bool).all fun rev =>
    decide (wBasisBudget (wRawTriangle fc f) (wCoordDirection vertical rev))

/-- `wBasisBudget` for an integer triangle and direction, in integer arithmetic. -/
def wBasisBudgetI (a b c q : IPt) : Bool :=
  let u : IPt := (b.1-a.1, b.2-a.2)
  let v : IPt := (c.1-a.1, c.2-a.2)
  let d := u.1*v.2-u.2*v.1
  let x := q.1*v.2-q.2*v.1
  let y := u.1*q.2-u.2*q.1
  decide (0<d ∧ -d≤4*x ∧ 4*x≤d ∧ -d≤4*y ∧ 4*y≤d)

/-- `wCoordDirection` as an integer point. -/
def wCoordDirectionI (y rev : Bool) : IPt :=
  let c : Int := if rev then -1 else 1
  if y then (0,c) else (c,0)

theorem wCoordDirection_toQ (y rev : Bool) : wCoordDirection y rev = toQ (wCoordDirectionI y rev) := by
  cases y <;> cases rev <;> rfl

theorem wBasisBudget_toQ (a b c q : IPt) :
    decide (wBasisBudget ⟨toQ a, toQ b, toQ c⟩ (toQ q)) = wBasisBudgetI a b c q := by
  unfold wBasisBudgetI
  apply decide_eq_decide.mpr
  unfold wBasisBudget
  simp only [pdet, sub, toQ]
  constructor
  · intro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4,
      by exact_mod_cast h5⟩
  · intro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4,
      by exact_mod_cast h5⟩

/-- `wCoordinateCheck` in integer arithmetic. -/
def wCoordinateCheckI (fc : Nat → Tri3) (f : Nat) : Bool :=
  ([false,true] : List Bool).all fun vertical => ([false,true] : List Bool).all fun rev =>
    wBasisBudgetI (FlatSep.pt (cid fc f 0)) (FlatSep.pt (cid fc f 1)) (FlatSep.pt (cid fc f 2))
      (wCoordDirectionI vertical rev)

theorem wCoordinateCheckI_eq : wCoordinateCheckI = wCoordinateCheck := by
  funext fc f
  unfold wCoordinateCheckI wCoordinateCheck wRawTriangle
  congr 1; funext y; congr 1; funext rev
  rw [wCoordDirection_toQ]
  exact (wBasisBudget_toQ _ _ _ _).symm

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private theorem wCoordinateA0 : (List.range' 0 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA1 : (List.range' 64 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA2 : (List.range' 128 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA3 : (List.range' 192 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA4 : (List.range' 256 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA5 : (List.range' 320 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA6 : (List.range' 384 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA7 : (List.range' 448 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA8 : (List.range' 512 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA9 : (List.range' 576 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA10 : (List.range' 640 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA11 : (List.range' 704 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA12 : (List.range' 768 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA13 : (List.range' 832 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA14 : (List.range' 896 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA15 : (List.range' 960 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA16 : (List.range' 1024 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA17 : (List.range' 1088 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA18 : (List.range' 1152 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA19 : (List.range' 1216 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA20 : (List.range' 1280 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA21 : (List.range' 1344 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA22 : (List.range' 1408 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA23 : (List.range' 1472 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA24 : (List.range' 1536 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA25 : (List.range' 1600 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA26 : (List.range' 1664 64).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
private theorem wCoordinateA27 : (List.range' 1728 22).all (wCoordinateCheck fcA)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
theorem w_coordinate_a (f : Nat) (hf : f<1750) : wCoordinateCheck fcA f=true := by
  by_cases h0 : f<64
  · exact List.all_eq_true.mp wCoordinateA0 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1 : f<128
  · exact List.all_eq_true.mp wCoordinateA1 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2 : f<192
  · exact List.all_eq_true.mp wCoordinateA2 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h3 : f<256
  · exact List.all_eq_true.mp wCoordinateA3 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h4 : f<320
  · exact List.all_eq_true.mp wCoordinateA4 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h5 : f<384
  · exact List.all_eq_true.mp wCoordinateA5 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h6 : f<448
  · exact List.all_eq_true.mp wCoordinateA6 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h7 : f<512
  · exact List.all_eq_true.mp wCoordinateA7 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h8 : f<576
  · exact List.all_eq_true.mp wCoordinateA8 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h9 : f<640
  · exact List.all_eq_true.mp wCoordinateA9 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h10 : f<704
  · exact List.all_eq_true.mp wCoordinateA10 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h11 : f<768
  · exact List.all_eq_true.mp wCoordinateA11 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h12 : f<832
  · exact List.all_eq_true.mp wCoordinateA12 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h13 : f<896
  · exact List.all_eq_true.mp wCoordinateA13 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h14 : f<960
  · exact List.all_eq_true.mp wCoordinateA14 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h15 : f<1024
  · exact List.all_eq_true.mp wCoordinateA15 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h16 : f<1088
  · exact List.all_eq_true.mp wCoordinateA16 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h17 : f<1152
  · exact List.all_eq_true.mp wCoordinateA17 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h18 : f<1216
  · exact List.all_eq_true.mp wCoordinateA18 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h19 : f<1280
  · exact List.all_eq_true.mp wCoordinateA19 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h20 : f<1344
  · exact List.all_eq_true.mp wCoordinateA20 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h21 : f<1408
  · exact List.all_eq_true.mp wCoordinateA21 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h22 : f<1472
  · exact List.all_eq_true.mp wCoordinateA22 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h23 : f<1536
  · exact List.all_eq_true.mp wCoordinateA23 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h24 : f<1600
  · exact List.all_eq_true.mp wCoordinateA24 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h25 : f<1664
  · exact List.all_eq_true.mp wCoordinateA25 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h26 : f<1728
  · exact List.all_eq_true.mp wCoordinateA26 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h27 : f<1750
  · exact List.all_eq_true.mp wCoordinateA27 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  omega

private theorem wCoordinateB0 : (List.range' 0 49).all (wCoordinateCheck fcB)=true := by rw [← wCoordinateCheckI_eq]; decide +kernel
theorem w_coordinate_b (f : Nat) (hf : f<49) : wCoordinateCheck fcB f=true := by
  by_cases h0 : f<49
  · exact List.all_eq_true.mp wCoordinateB0 f (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  omega

theorem w_coordinate_carry (fc : Nat → Tri3) (f : Nat) (h : wCoordinateCheck fc f=true)
    (vert rev : Bool) (i : Fin 3) :
    let t := wRawTriangle fc f
    let v := wBasisShift t (wCoordDirection vert rev)
    AdmW 4 (wShiftWeight i v) ∧ sub (carry t (wShiftWeight i v)) (carry t (wVertexWeight i))=wCoordDirection vert rev := by
  intro t v
  have hm : vert∈([false,true] : List Bool) := by cases vert <;> decide
  have hr : rev∈([false,true] : List Bool) := by cases rev <;> decide
  have hp := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h vert hm) rev hr)
  have hs := w_basis_sound _ _ hp
  exact ⟨w_shift_admissible i v hs.1 hs.2.1,(w_carry_shift t i v).trans hs.2.2⟩

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_coordinate_a
#print axioms ConvexUnfolding.SectionJ.Canonical.w_coordinate_b
#print axioms ConvexUnfolding.SectionJ.Canonical.w_coordinate_carry
