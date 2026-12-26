import ConvexUnfolding.Development.SpatialDevelopmentCertificate

namespace Bridge.Apex
open ConvexUnfolding.RationalArea ConvexUnfolding.SpatialDevelopmentCertificate

def x (r e : Rat) := e / (r*r)
def arm (r e : Rat) := r * (2 + x r e / 2)
def ratio (r e : Rat) := (arm r e * arm r e - e) / (2 * arm r e)
def diagonal (r e : Rat) := (arm r e * arm r e + e) / (2 * arm r e)

private theorem div_pos {s t : Rat} (hs : 0 < s) (ht : 0 < t) : 0 < s / t :=
  Rat.mul_pos hs (Rat.inv_pos.mpr ht)

theorem x_nonneg {r e : Rat} (hr : 0 < r) (he : 0 ≤ e) : 0 ≤ x r e :=
  Rat.mul_nonneg he (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hr hr)))

theorem arm_pos {r e : Rat} (hr : 0 < r) (he : 0 ≤ e) : 0 < arm r e := by
  have := x_nonneg hr he
  exact Rat.mul_pos hr (by grind)

private theorem direction {a e : Rat} (ha : 0 < a) :
    ((a*a-e)/(2*a))*((a*a-e)/(2*a)) + e =
    ((a*a+e)/(2*a))*((a*a+e)/(2*a)) := by
  have nz : 2*a ≠ 0 := by grind
  have := Rat.mul_inv_cancel _ nz
  simp only [Rat.div_def]
  grind only

theorem pythagoras {r e : Rat} (hr : 0 < r) (he : 0 ≤ e) :
    ratio r e * ratio r e + e = diagonal r e * diagonal r e :=
  direction (arm_pos hr he)

theorem diagonal_pos {r e : Rat} (hr : 0 < r) (he : 0 ≤ e) : 0 < diagonal r e := by
  have ha := arm_pos hr he
  have := Rat.mul_pos ha ha
  exact div_pos (by grind) (by grind)

private theorem ratio_aux {r e a t : Rat} (hr : 0 < r) (ha : 0 < a) (ht : 0 ≤ t)
    (heq : a = r*(2+t/2)) (he : e = t*(r*r)) :
    ((a*a-e)/(2*a)) / r = 1 + t*t/(16+4*t) := by
  have pos : 0 < 16+4*t := by grind
  have ae : 2*a ≠ 0 := by grind
  have rn : r ≠ 0 := Rat.ne_of_gt hr
  have tn := Rat.ne_of_gt pos
  have ia := Rat.mul_inv_cancel _ ae
  have ir := Rat.mul_inv_cancel _ rn
  have it := Rat.mul_inv_cancel _ tn
  grind

theorem ratio_identity {r e : Rat} (hr : 0 < r) (he : 0 ≤ e) :
    ratio r e / r = 1 + x r e * x r e / (16+4*x r e) :=
  ratio_aux hr (arm_pos hr he) (x_nonneg hr he) rfl
    (Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos hr hr))).symm

theorem ratio_bounds {r e : Rat} (hr : 0 < r) (he : 0 ≤ e) :
    r ≤ ratio r e ∧ ratio r e ≤ (1 + x r e * x r e / 16) * r := by
  have h := ratio_identity hr he
  let y := x r e
  have hy : 0 ≤ y := x_nonneg hr he
  have dn : 0 < 16+4*y := by grind
  have y2 := rational_square_nonneg y
  have nonneg : 0 ≤ y*y/(16+4*y) := Rat.mul_nonneg y2 (Rat.le_of_lt (Rat.inv_pos.mpr dn))
  have le : y*y/(16+4*y) ≤ y*y/16 := by
    apply Rat.le_of_mul_le_mul_right _ dn
    rw [Rat.div_mul_cancel (Rat.ne_of_gt dn)]
    have := Rat.mul_nonneg y2 hy
    grind
  have low := Rat.mul_le_mul_of_nonneg_right nonneg (Rat.le_of_lt hr)
  have high := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt hr)
  have eq := congrArg (fun a => a*r) h
  change ratio r e / r * r = (1 + y*y/(16+4*y))*r at eq
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hr)] at eq
  rw [eq]
  change _ ∧ _ ≤ (1+y*y/16)*r
  grind

def cyclic (q : SpatialTriangle) : Fin 3 → SpatialTriangle
  | 0 => ⟨q.b,q.c,q.a⟩
  | 1 => ⟨q.c,q.a,q.b⟩
  | _ => q

def mix (q : SpatialTriangle) (u v w h : Rat) (n : Q3) : Q3 :=
  ⟨u*q.a.x + v*q.b.x + w*q.c.x + h*n.x,
   u*q.a.y + v*q.b.y + w*q.c.y + h*n.y,
   u*q.a.z + v*q.b.z + w*q.c.z + h*n.z⟩

structure Input where
  parent : SpatialTriangle
  area : Rat
  height : Rat
  weight : Fin 3 → Rat

namespace Input
variable (D : Input)

def r (i : Fin 3) := D.area * D.weight i / D.height
def e (i : Fin 3) := sq3 (sideU (cyclic D.parent i))
def R (i : Fin 3) := ratio (D.r i) (D.e i)
def total := D.R 0 + D.R 1 + D.R 2
def height' := D.area / D.total
def weight' (i : Fin 3) := D.R i / D.total
def doubled (i : Fin 3) := D.height' * diagonal (D.r i) (D.e i)
def normal := scale3 (1/D.area) (cross3 (sideU D.parent) (sideV D.parent))
def tip := mix D.parent (D.weight' 0) (D.weight' 1) (D.weight' 2) D.height' D.normal
def child (i : Fin 3) : SpatialTriangle :=
  ⟨(cyclic D.parent i).a, (cyclic D.parent i).b, D.tip⟩

structure Ready : Prop where
  areaPos : 0 < D.area
  cert : AreaCertificate D.parent D.area
  heightPos : 0 < D.height
  interior : ∀ i, 0 < D.weight i
  normalized : D.weight 0 + D.weight 1 + D.weight 2 = 1

private theorem norm_nonnegative (a : Q3) : 0 ≤ sq3 a := by
  have hx := rational_square_nonneg a.x
  have hy := rational_square_nonneg a.y
  have hz := rational_square_nonneg a.z
  unfold sq3 dot3
  grind

theorem e_nonnegative (i : Fin 3) : 0 ≤ D.e i := norm_nonnegative _

variable {D} (ok : D.Ready)

namespace Ready
include ok

theorem r_pos (i : Fin 3) : 0 < D.r i :=
  div_pos (Rat.mul_pos ok.areaPos (ok.interior i)) ok.heightPos

theorem R_pos (i : Fin 3) : 0 < D.R i :=
  Lean.Grind.Preorder.lt_of_lt_of_le (ok.r_pos i)
    (ratio_bounds (ok.r_pos i) (D.e_nonnegative i)).1

theorem total_pos : 0 < D.total := by
  have a := ok.R_pos 0
  have b := ok.R_pos 1
  have c := ok.R_pos 2
  unfold total
  grind only

theorem height'_pos : 0 < D.height' := div_pos ok.areaPos ok.total_pos

theorem weight'_pos (i : Fin 3) : 0 < D.weight' i := div_pos (ok.R_pos i) ok.total_pos

theorem weights_sum : D.weight' 0 + D.weight' 1 + D.weight' 2 = 1 := by
  have := Rat.mul_inv_cancel _ (Rat.ne_of_gt ok.total_pos)
  unfold weight'
  rw [Rat.div_def,Rat.div_def,Rat.div_def,←Rat.add_mul,←Rat.add_mul]
  exact this

theorem doubled_pos (i : Fin 3) : 0 < D.doubled i :=
  Rat.mul_pos ok.height'_pos (diagonal_pos (ok.r_pos i) (D.e_nonnegative i))

theorem square (i : Fin 3) :
    D.doubled i * D.doubled i =
      (D.area * D.weight' i) * (D.area * D.weight' i) + D.height'*D.height'*D.e i := by
  have ratio_eq : D.area * D.weight' i = D.height' * D.R i := by
    unfold height' weight'
    simp only [Rat.div_def]
    grind only
  rw [ratio_eq]
  have hyp := pythagoras (ok.r_pos i) (D.e_nonnegative i)
  have cert := congrArg (fun c => D.height' * D.height' * c) hyp
  simp only [doubled,R] at *
  grind only

end Ready
end Input

private def after : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | _ => 0

private theorem cases3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

private theorem cyclic_cross (q : SpatialTriangle) (i : Fin 3) :
    cross3 (sideU (cyclic q i)) (sideV (cyclic q i)) = cross3 (sideU q) (sideV q) := by
  rcases cases3 i with rfl|rfl|rfl <;>
    simp [cyclic,sideU,sideV,cross3,sub3] <;> grind

private theorem cyclic_mix (q : SpatialTriangle) (a : Fin 3 → Rat) (h : Rat) (n : Q3) (i : Fin 3) :
    mix q (a 0) (a 1) (a 2) h n =
    mix (cyclic q i) (a (after i)) (a (after (after i))) (a i) h n := by
  rcases cases3 i with rfl|rfl|rfl <;> simp [cyclic,after,mix] <;> grind

private theorem norm_split (P Q : Q3) (w h : Rat) (orth : dot3 P Q = 0) :
    sq3 (sub3 (scale3 w P) (scale3 (-h) Q)) =
      w*w*sq3 P + h*h*sq3 Q := by
  simp only [sq3,dot3,sub3,scale3] at orth ⊢
  grind only

private theorem cross_split (q : SpatialTriangle) (u v w h : Rat) (n : Q3)
    (norm : u+v+w = 1) :
    cross3 (sideU q) (sub3 (mix q u v w h n) q.a) =
    sub3 (scale3 w (cross3 (sideU q) (sideV q)))
      (scale3 (-h) (cross3 (sideU q) n)) := by
  have rest : u = 1-v-w := by grind only
  rw [rest]
  simp only [sideU,sideV,cross3,sub3,scale3,mix,Q3.mk.injEq]
  grind only

private theorem normal_unit {P : Q3} {a : Rat} (nz : a ≠ 0) (cert : a*a = sq3 P) :
    sq3 (scale3 (1/a) P) = 1 := by
  have scalar : sq3 (scale3 (1/a) P) = (1/a)*(1/a)*sq3 P := by
    unfold sq3 dot3 scale3
    grind
  rw [scalar,←cert]
  grind

private theorem side_orthogonal (u v : Q3) (a : Rat) :
    dot3 u (scale3 (1/a) (cross3 u v)) = 0 := by
  have hp := cross3_dot_left u v
  simp only [scale3,dot3] at hp ⊢
  grind only

private theorem normal_orthogonal (u P : Q3) (a : Rat) :
    dot3 P (cross3 u (scale3 (1/a) P)) = 0 := by
  simp only [dot3,cross3,scale3]
  grind only

theorem area_formula (q : SpatialTriangle) (u v w h A : Rat) (n : Q3)
    (cert : AreaCertificate q A) (normal : n = scale3 (1/A) (cross3 (sideU q) (sideV q)))
    (norm : u+v+w = 1) :
    sq3 (cross3 (sideU q) (sub3 (mix q u v w h n) q.a)) =
      (A*w)*(A*w) + h*h*sq3 (sideU q) := by
  have unit : sq3 n = 1 := by rw [normal]; exact normal_unit cert.1 cert.2
  have perp : dot3 (sideU q) n = 0 := by rw [normal]; exact side_orthogonal _ _ _
  have orth : dot3 (cross3 (sideU q) (sideV q)) (cross3 (sideU q) n) = 0 := by
    rw [normal]; exact normal_orthogonal _ _ _
  rw [cross_split q u v w h n norm, norm_split _ _ _ _ orth, ← cert.2,
    cross3_sq, unit, perp]
  grind only

namespace Input.Ready
variable {D : Input}

theorem certificates (ok : D.Ready) (i : Fin 3) :
    0 < D.doubled i ∧ AreaCertificate (D.child i) (D.doubled i) := by
  refine ⟨ok.doubled_pos i, Rat.ne_of_gt (ok.doubled_pos i), ?_⟩
  have sum : D.weight' (after i) + D.weight' (after (after i)) + D.weight' i = 1 := by
    have h := ok.weights_sum
    rcases cases3 i with rfl|rfl|rfl <;> simp only [after] <;> grind only
  have cert : AreaCertificate (cyclic D.parent i) D.area :=
    ⟨ok.cert.1,by rw [cyclic_cross]; exact ok.cert.2⟩
  have normal : D.normal =
      scale3 (1 / D.area) (cross3 (sideU (cyclic D.parent i)) (sideV (cyclic D.parent i))) := by
    rw [cyclic_cross]; rfl
  change D.doubled i * D.doubled i =
    sq3 (cross3 (sideU (cyclic D.parent i)) (sub3 D.tip (cyclic D.parent i).a))
  rw [tip,cyclic_mix D.parent D.weight' D.height' D.normal i,
    area_formula _ _ _ _ _ _ _ cert normal sum]
  exact ok.square i

theorem ratio_errors (ok : D.Ready) {δ : Rat} (small : ∀ i,
    x (D.r i) (D.e i) * x (D.r i) (D.e i) ≤ 16 * δ) (i : Fin 3) :
    D.r i ≤ D.R i ∧ D.R i ≤ (1+δ)*D.r i := by
  obtain ⟨lo,hi⟩ := ratio_bounds (ok.r_pos i) (D.e_nonnegative i)
  refine ⟨lo, Rat.le_trans hi ?_⟩
  exact Rat.mul_le_mul_of_nonneg_right (by have := small i; grind) (Rat.le_of_lt (ok.r_pos i))

theorem normalized_errors (ok : D.Ready) {δ : Rat} (nonneg : 0 ≤ δ)
    (small : ∀ i, x (D.r i) (D.e i) * x (D.r i) (D.e i) ≤ 16 * δ) :
    0 ≤ D.height - D.height' ∧ D.height - D.height' ≤ δ * D.height ∧
    ∀ i, -(δ * D.weight i) ≤ D.weight' i - D.weight i ∧
      D.weight' i - D.weight i ≤ δ * D.weight i := by
  have old (i : Fin 3) : D.height * D.r i = D.area * D.weight i := by
    unfold r
    rw [Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt ok.heightPos)]
  have curr (i : Fin 3) : D.height' * D.R i = D.area * D.weight' i := by
    unfold height' weight'
    simp only [Rat.div_def]
    grind only
  let prev := D.r 0 + D.r 1 + D.r 2
  have hprev : D.height * prev = D.area := by
    unfold prev
    rw [Rat.mul_add, Rat.mul_add, old, old, old, ← Rat.mul_add, ← Rat.mul_add,
      ok.normalized,Rat.mul_one]
  have hcurr : D.height' * D.total = D.area := Rat.div_mul_cancel (Rat.ne_of_gt ok.total_pos)
  have sum : prev ≤ D.total ∧ D.total ≤ (1+δ)*prev := by
    obtain ⟨l0,h0⟩ := ok.ratio_errors small 0
    obtain ⟨l1,h1⟩ := ok.ratio_errors small 1
    obtain ⟨l2,h2⟩ := ok.ratio_errors small 2
    unfold prev total
    grind only
  have down : D.height' ≤ D.height := by
    apply Rat.le_of_mul_le_mul_right _ ok.total_pos
    rw [hcurr,←hprev]
    exact Rat.mul_le_mul_of_nonneg_left sum.1 (Rat.le_of_lt ok.heightPos)
  have up : D.height ≤ (1+δ)*D.height' := by
    apply Rat.le_of_mul_le_mul_right _ ok.total_pos
    have := Rat.mul_le_mul_of_nonneg_left sum.2 (Rat.le_of_lt ok.heightPos)
    rw [Rat.mul_assoc, hcurr, ←hprev]
    grind only
  have decrease := Rat.mul_le_mul_of_nonneg_left down nonneg
  refine ⟨by grind only, by grind only, ?_⟩
  intro i
  obtain ⟨lo,hi⟩ := ok.ratio_errors small i
  have smallWeight : D.weight' i ≤ (1+δ)*D.weight i := by
    apply Rat.le_of_mul_le_mul_right _ ok.areaPos
    have h1 := Rat.mul_le_mul_of_nonneg_right down (Rat.le_of_lt (ok.R_pos i))
    have h2 := Rat.mul_le_mul_of_nonneg_left hi (Rat.le_of_lt ok.heightPos)
    rw [curr] at h1
    rw [show D.height * ((1+δ)*D.r i) = (1+δ)*(D.height*D.r i) by grind only,
      old] at h2
    grind only
  have bigWeight : D.weight i ≤ (1+δ)*D.weight' i := by
    apply Rat.le_of_mul_le_mul_right _ ok.areaPos
    have h1 := Rat.mul_le_mul_of_nonneg_left lo (Rat.le_of_lt ok.heightPos)
    have h2 := Rat.mul_le_mul_of_nonneg_right up (Rat.le_of_lt (ok.R_pos i))
    rw [old] at h1
    rw [Rat.mul_assoc, curr] at h2
    grind only
  constructor
  · by_cases less : D.weight' i ≤ D.weight i
    · have := Rat.mul_le_mul_of_nonneg_left less nonneg
      grind only
    · have := Rat.mul_nonneg nonneg (Rat.le_of_lt (ok.interior i))
      grind
  · grind only

private theorem error_product {v D w L : Rat} (sign : -w ≤ D) (sign' : D ≤ w)
    (lo : -L ≤ v) (hi : v ≤ L) : -(w*L) ≤ D*v ∧ D*v ≤ w*L := by
  have n : 0 ≤ w := by grind only
  have a := Rat.mul_le_mul_of_nonneg_left hi n
  have b := Rat.mul_le_mul_of_nonneg_left lo n
  by_cases hv : 0 ≤ v
  · have c := Rat.mul_le_mul_of_nonneg_right sign hv
    have d := Rat.mul_le_mul_of_nonneg_right sign' hv
    grind only
  · have nv : 0 ≤ -v := by grind
    have c := Rat.mul_le_mul_of_nonneg_right sign nv
    have d := Rat.mul_le_mul_of_nonneg_right sign' nv
    grind only

theorem coordinate_error (ok : D.Ready) {δ : Rat} (nonneg : 0 ≤ δ)
    (small : ∀ i, x (D.r i) (D.e i) * x (D.r i) (D.e i) ≤ 16 * δ)
    (v : Fin 3 → Rat) (n L B : Rat) (hv : ∀ i, -L ≤ v i ∧ v i ≤ L)
    (hn : -B ≤ n ∧ n ≤ B) :
    let difference := (D.weight' 0 - D.weight 0)*v 0 +
      (D.weight' 1 - D.weight 1)*v 1 + (D.weight' 2 - D.weight 2)*v 2 +
      (D.height' - D.height)*n;
    -(δ*(L+D.height*B)) ≤ difference ∧ difference ≤ δ*(L+D.height*B) := by
  intro difference
  obtain ⟨n0,n1,hw⟩ := ok.normalized_errors nonneg small
  have m := Rat.mul_nonneg nonneg (Rat.le_of_lt ok.heightPos)
  have ht := error_product (w := δ*D.height) (D := D.height'-D.height)
    (by grind only) (by grind only) hn.1 hn.2
  have hs (i : Fin 3) := error_product (hw i).1 (hw i).2 (hv i).1 (hv i).2
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have total := congrArg (fun t => δ*t*L) ok.normalized
  unfold difference
  grind only

end Input.Ready
end Bridge.Apex
