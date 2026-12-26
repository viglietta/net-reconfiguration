import ConvexUnfolding.Development.SpatialDevelopmentCertificate

namespace Bridge.LineCorrection

open ConvexUnfolding.RationalArea
open ConvexUnfolding.SpatialDevelopmentCertificate

def Q (m c : Rat) := m*m + 4*c*c
def a (t m c : Rat) := t*t*Q m c/4
def f (x : Rat) := 1-x
def k (x : Rat) := x*f x*f x
def s (x : Rat) := f x/(1-k x)
def mult (x : Rat) := (1+k x)/(1-k x)

def height (t m c y : Rat) := t*s (a t m c)*(m*y+c)
def pt (t m c y : Rat) : Q3 := ⟨1/2, y, height t m c y⟩
def meet (t m c n d : Rat) :=
  (s (a t m c)*c-s (a t n d)*d)/(s (a t n d)*n-s (a t m c)*m)

def L : Q3 := ⟨0,0,0⟩
def R : Q3 := ⟨1,0,0⟩

theorem a_nonneg (t m c : Rat) : 0 ≤ a t m c := by
  have q : 0 ≤ Q m c := by
    have := rational_square_nonneg m
    have := rational_square_nonneg c
    unfold Q
    grind
  have := Rat.mul_nonneg (rational_square_nonneg t) q
  unfold a
  grind

variable {x : Rat}

theorem k_bounds (lo : 0 ≤ x) (hi : x ≤ 1/2) : 0 ≤ k x ∧ k x ≤ x := by
  have hf : 0 ≤ f x := by unfold f; grind
  have hf' : f x ≤ 1 := by unfold f; grind
  have p := Rat.mul_nonneg lo hf
  have a1 := Rat.mul_le_mul_of_nonneg_left hf' lo
  have a2 := Rat.mul_le_mul_of_nonneg_left hf' p
  exact ⟨Rat.mul_nonneg p hf, by unfold k; grind⟩

theorem denominator (lo : 0 ≤ x) (hi : x ≤ 1/2) : 1/2 ≤ 1-k x := by
  have := (k_bounds lo hi).2
  grind

theorem denominator_pos (lo : 0 ≤ x) (hi : x ≤ 1/2) : 0 < 1-k x := by
  have := denominator lo hi
  grind

theorem mult_pos (lo : 0 ≤ x) (hi : x ≤ 1/2) : 0 < mult x := by
  have := (k_bounds lo hi).1
  rw [mult,Rat.div_def]
  exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr (denominator_pos lo hi))

theorem error_exact (lo : 0 ≤ x) (hi : x ≤ 1/2) :
    (1-s x)*(1-k x) = x*x*(2-x) := by
  have eq : s x * (1-k x) = f x := Rat.div_mul_cancel (Rat.ne_of_gt (denominator_pos lo hi))
  calc
    _ = (1-k x) - s x*(1-k x) := by grind
    _ = _ := by rw [eq]; unfold k f; grind

theorem error (lo : 0 ≤ x) (hi : x ≤ 1/2) :
    0 ≤ 1-s x ∧ 1-s x ≤ 4*x*x := by
  have den := denominator_pos lo hi
  have eq := error_exact lo hi
  have sq := rational_square_nonneg x
  have nn := Rat.mul_nonneg sq (show 0 ≤ 2-x by grind)
  have cap := Rat.mul_le_mul_of_nonneg_left (show 2-x ≤ 2 by grind) sq
  have pos := Rat.mul_le_mul_of_nonneg_left (denominator lo hi) sq
  constructor
  · apply Rat.le_of_mul_le_mul_right _ den
    rw [eq]
    grind
  · apply Rat.le_of_mul_le_mul_right _ den
    rw [eq]
    grind

theorem quartic (t m c : Rat) (small : a t m c ≤ 1/2) :
    0 ≤ 1-s (a t m c) ∧ 1-s (a t m c) ≤ t^4 * (Q m c)^2 / 4 := by
  have eq : 4*a t m c*a t m c = t^4 * (Q m c)^2 / 4 := by unfold a; grind
  rw [← eq]
  exact error (a_nonneg t m c) small

theorem square (lo : 0 ≤ x) (hi : x ≤ 1/2) :
    mult x * mult x = 1 + 4*x*s x*s x := by
  have hd := Rat.ne_of_gt (denominator_pos lo hi)
  have sm : s x * (1-k x) = f x := Rat.div_mul_cancel hd
  have mm : mult x * (1-k x) = 1+k x := Rat.div_mul_cancel hd
  have h1 := Rat.mul_inv_cancel _ hd
  have h2 : (1+k x)*(1+k x) = (1-k x)*(1-k x) + 4*x*f x*f x := by
    unfold k
    grind
  have aux : mult x * mult x * ((1-k x)*(1-k x)) =
      (1 + 4*x*s x*s x) * ((1-k x)*(1-k x)) := by
    calc
      _ = (mult x * (1-k x)) * (mult x * (1-k x)) := by grind
      _ = _ := by rw [mm,h2,← sm]; grind
  calc
    _ = mult x * mult x * ((1-k x)*(1-k x)) * ((1-k x)⁻¹*(1-k x)⁻¹) := by grind
    _ = _ := by rw [aux]; grind

theorem graph_factor (t m c : Rat) (small : a t m c ≤ 1/2) :
    let u := t*s (a t m c)
    mult (a t m c) * mult (a t m c) = 1 + u*u*(m*m+4*c*c) := by
  rw [square (a_nonneg t m c) small]
  generalize s (a t m c) = z
  unfold a Q
  grind

theorem root_fixed (t m c y : Rat) (root : m*y+c=0) : height t m c y = 0 := by
  simp [height,root,Rat.mul_zero]

theorem meet_correct (t m c n d : Rat) (diff : s (a t n d)*n - s (a t m c)*m ≠ 0) :
    pt t m c (meet t m c n d) = pt t n d (meet t m c n d) := by
  have eq : meet t m c n d * (s (a t n d)*n - s (a t m c)*m) =
      s (a t m c)*c-s (a t n d)*d := Rat.div_mul_cancel diff
  simp only [pt, Q3.mk.injEq, height]
  grind

private theorem fan_square (b u m c y z : Rat) (root : b = 0 ∨ b = 1) :
    let q : SpatialTriangle :=
      ⟨⟨b,0,0⟩, ⟨1/2, y, u*(m*y+c)⟩, ⟨1/2, z, u*(m*z+c)⟩⟩
    sq3 (cross3 (sideU q) (sideV q)) =
      (z-y)*(z-y)/4 * (1+u*u*(m*m+4*c*c)) := by
  rcases root with rfl | rfl <;>
    simp only [sideU, sideV, sq3, dot3, cross3, sub3] <;> grind

def fanArea (t m c y z : Rat) := (z-y)*mult (a t m c)/2

theorem fans (t m c y z : Rat) (small : a t m c ≤ 1/2) (ordered : y < z) :
    let δ := fanArea t m c y z
    0 < δ ∧ AreaCertificate ⟨L, pt t m c y, pt t m c z⟩ δ ∧
      AreaCertificate ⟨R, pt t m c y, pt t m c z⟩ δ := by
  have area : 0 < fanArea t m c y z := by
    have pos := Rat.mul_pos (show 0 < z-y by grind) (mult_pos (a_nonneg t m c) small)
    unfold fanArea
    grind
  have cert (b : Rat) (hb : b = 0 ∨ b = 1) :
      AreaCertificate ⟨⟨b,0,0⟩, pt t m c y, pt t m c z⟩ (fanArea t m c y z) := by
    refine ⟨Rat.ne_of_gt area, ?_⟩
    unfold pt height
    rw [fan_square b (t*s (a t m c)) m c y z hb, ← graph_factor t m c small]
    unfold fanArea
    grind
  exact ⟨area, cert 0 (.inl rfl), cert 1 (.inr rfl)⟩

theorem bottom (t m y : Rat) (small : a t m 0 ≤ 1/2) (hy : 0 < y) :
    let δ := y*mult (a t m 0)
    0 < δ ∧ AreaCertificate ⟨L,R,pt t m 0 y⟩ δ := by
  have area := Rat.mul_pos hy (mult_pos (a_nonneg t m 0) small)
  refine ⟨area, Rat.ne_of_gt area, ?_⟩
  have gf := graph_factor t m 0 small
  simp only [L, R, pt, height, sideU, sideV, sq3, dot3, cross3, sub3]
  grind

private theorem prod {x y u v : Rat}
    (hx : -u ≤ x ∧ x ≤ u) (hy : -v ≤ y ∧ y ≤ v) :
    -(u*v) ≤ x*y ∧ x*y ≤ u*v := by
  have p := Rat.mul_nonneg (show 0 ≤ u-x by grind) (show 0 ≤ v-y by grind)
  have q := Rat.mul_nonneg (show 0 ≤ u+x by grind) (show 0 ≤ v+y by grind)
  have r := Rat.mul_nonneg (show 0 ≤ u-x by grind) (show 0 ≤ v+y by grind)
  have s := Rat.mul_nonneg (show 0 ≤ u+x by grind) (show 0 ≤ v-y by grind)
  grind

private theorem gap_bound {m n v w M E : Rat} (gap : m < n)
    (hm : -M ≤ m ∧ m ≤ M) (hn : -M ≤ n ∧ n ≤ M)
    (hv : 0 ≤ 1-v) (hw : 0 ≤ 1-w) (err : (1-v)+(1-w) ≤ E)
    (small : M*E ≤ (n-m)/2) :
    0 < w*n-v*m ∧ (n-m)/2 ≤ w*n-v*m := by
  have a := Rat.mul_le_mul_of_nonneg_right hm.1 hv
  have b := Rat.mul_le_mul_of_nonneg_right hn.2 hw
  have e := Rat.mul_le_mul_of_nonneg_left err (show 0 ≤ M by grind)
  grind

private theorem ordinates {Y y z m n c d v w E : Rat}
    (gap0 : m < n) (h1 : m*y + c = z) (h2 : n*y + d = z) (hz : 0 ≤ z)
    (meets : Y*(w*n-v*m) = v*c-w*d)
    (hv : 0 ≤ 1-v) (hw : 0 ≤ 1-w) (err : (1-v)+(1-w) ≤ E)
    (slope : (n-m)/2 ≤ w*n-v*m) :
    -(2*E*z) ≤ (n-m)*(Y-y) ∧ (n-m)*(Y-y) ≤ 2*E*z := by
  have shift : (w*n-v*m)*(Y-y) = (v-w)*z := by grind
  have a := Rat.mul_le_mul_of_nonneg_right (show -E ≤ v-w by grind) hz
  have b := Rat.mul_le_mul_of_nonneg_right (show v-w ≤ E by grind) hz
  have e := Rat.mul_nonneg (show 0 ≤ E by grind) hz
  have gap : 0 < n-m := by grind
  rcases (Rat.le_total : 0 ≤ Y-y ∨ Y-y ≤ 0) with positive | negative
  · have h := Rat.mul_le_mul_of_nonneg_right slope positive
    have := Rat.mul_nonneg (Rat.le_of_lt gap) positive
    grind
  · have neg : 0 ≤ -(Y-y) := by grind
    have h := Rat.mul_le_mul_of_nonneg_right slope neg
    have := Rat.mul_nonneg (Rat.le_of_lt gap) neg
    grind

private theorem heights {Y y z m n c v M E : Rat}
    (h1 : m*y + c = z) (gap : m < n) (hz : 0 ≤ z)
    (hm : -M ≤ m ∧ m ≤ M) (hv : 0 ≤ v)
    (ev : 0 ≤ 1-v) (emax : 1-v ≤ E)
    (pos : -(2*E*z) ≤ (n-m)*(Y-y) ∧ (n-m)*(Y-y) ≤ 2*E*z) :
    -((n-m+2*M)*E*z) ≤ (n-m)*(v*(m*Y+c)-z) ∧
      (n-m)*(v*(m*Y+c)-z) ≤ (n-m+2*M)*E*z := by
  have ab := prod (show -(1:Rat) ≤ v ∧ v ≤ 1 by grind) hm
  have term := prod ab pos
  have leg := Rat.mul_le_mul_of_nonneg_right emax hz
  have e := Rat.mul_le_mul_of_nonneg_left leg (show 0 ≤ n-m by grind)
  have nn := Rat.mul_nonneg (show 0 ≤ n-m by grind) (Rat.mul_nonneg ev hz)
  have le := Rat.mul_nonneg (show 0 ≤ n-m by grind)
    (Rat.mul_nonneg (show 0 ≤ E by grind) hz)
  have eq : (n-m)*(v*(m*Y+c)-z) =
      v*m*((n-m)*(Y-y)) - (n-m)*((1-v)*z) := by grind
  grind

def tolerance (t m c n d : Rat) := t^4 * ((Q m c)^2 + (Q n d)^2) / 4

theorem stable (t m c n d y z M : Rat)
    (left : m*y + c = z) (right : n*y + d = z) (hz : 0 ≤ z) (gap : m < n)
    (hm : -M ≤ m ∧ m ≤ M) (hn : -M ≤ n ∧ n ≤ M)
    (small1 : a t m c ≤ 1/2) (small2 : a t n d ≤ 1/2)
    (smallGap : M * tolerance t m c n d ≤ (n-m)/2) :
    let v := s (a t m c)
    let w := s (a t n d)
    let E := tolerance t m c n d
    let Y := meet t m c n d
    0 < w*n-v*m ∧
    pt t m c Y = pt t n d Y ∧
    (-(2*E*z) ≤ (n-m)*(Y-y) ∧ (n-m)*(Y-y) ≤ 2*E*z) ∧
    (-((n-m+2*M)*E*z) ≤ (n-m)*(v*(m*Y+c)-z) ∧
      (n-m)*(v*(m*Y+c)-z) ≤ (n-m+2*M)*E*z) := by
  intro v w E Y
  have hv := quartic t m c small1
  have hw := quartic t n d small2
  have err : (1-v)+(1-w) ≤ E := by
    unfold v w E tolerance
    grind
  obtain ⟨pos, safe⟩ := gap_bound gap hm hn hv.1 hw.1 err smallGap
  have den := Rat.ne_of_gt pos
  have eq : Y*(w*n-v*m) = v*c-w*d := Rat.div_mul_cancel den
  have result := ordinates gap left right hz eq hv.1 hw.1 err safe
  have nonneg : 0 ≤ v := by
    unfold v s
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by unfold f; grind)
      (Rat.le_of_lt (Rat.inv_pos.mpr (denominator_pos (a_nonneg t m c) small1)))
  exact ⟨pos, meet_correct t m c n d den, result,
    heights left gap hz hm nonneg hv.1 (by have := hw.1; unfold w at err; grind) result⟩

end Bridge.LineCorrection
