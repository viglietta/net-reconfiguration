import ConvexUnfolding.Input.SpatialInputBounds
import ConvexUnfolding.Nets.Body.TemplateAll
import Bridge.LineCorrection
import Bridge.Apex

namespace Bridge.BitSize

open ConvexUnfolding.RationalHeight ConvexUnfolding.RationalArea
open ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.SpatialInputBounds
open ConvexUnfolding.SectionI

variable {B : Nat}

private theorem four : Height 2 4 := by unfold Height; decide +kernel

section Line
open LineCorrection
variable {t m c n d : Rat}

theorem line (ht : Height B t) (hm : Height B m) (hc : Height B c) :
    Height (24*B+24) (s (a t m c)) ∧ Height (36*B+36) (mult (a t m c)) := by
  have hq := height_add (height_mul hm hm) (height_mul (height_mul four hc) hc)
  have ha := height_div (height_mul (height_mul ht ht) hq) four
  have hf := height_sub height_one ha
  have hk := height_mul (height_mul ha hf) hf
  have hd := height_sub height_one hk
  exact ⟨height_mono (height_div hf hd) (by omega),
    height_mono (height_div (height_add height_one hk) hd) (by omega)⟩

theorem ordinate (ht : Height B t) (hm : Height B m) (hc : Height B c)
    (hn : Height B n) (hd : Height B d) :
    Height (100*B+98) (meet t m c n d) := by
  have left := (line ht hm hc).1
  have right := (line ht hn hd).1
  have num := height_sub (height_mul left hc) (height_mul right hd)
  have den := height_sub (height_mul right hn) (height_mul left hm)
  exact height_mono (height_div num den) (by omega)

theorem point (ht : Height B t) (hm : Height B m) (hc : Height B c)
    {y : Rat} (hy : Height (100*B+98) y) :
    Point3Height (127*B+123) (pt t m c y) := by
  have hs := (line ht hm hc).1
  have hz := height_mul (height_mul ht hs) (height_add (height_mul hm hy) hc)
  exact ⟨height_mono (height_div height_one height_two) (by omega),
    height_mono hy (by omega), height_mono hz (by omega)⟩

theorem intersection (ht : Height B t) (hm : Height B m) (hc : Height B c)
    (hn : Height B n) (hd : Height B d) :
    Point3Height (127*B+123) (pt t m c (meet t m c n d)) :=
  point ht hm hc (ordinate ht hm hc hn hd)

theorem linkArea (ht : Height B t) (hm : Height B m) (hc : Height B c)
    {y z : Rat} (hy : Height (100*B+98) y) (hz : Height (100*B+98) z) :
    Height (236*B+234) (fanArea t m c y z) :=
  height_mono (height_div (height_mul (height_sub hz hy) (line ht hm hc).2)
    height_two) (by omega)

theorem bottomArea (ht : Height B t) (hm : Height B m)
    {y : Rat} (hy : Height (100*B+98) y) :
    Height (136*B+134) (y * mult (a t m 0)) :=
  height_mono (height_mul hy (line ht hm (height_mono height_zero (Nat.zero_le B))).2) (by omega)

theorem lineBits (ht : Height B t) (hm : Height B m) (hc : Height B c)
    {y z : Rat} (hy : Height (100*B+98) y) (hz : Height (100*B+98) z) :
    Con.ratBits (pt t m c y).y ≤ 100*B+99 ∧
    Con.ratBits (pt t m c y).z ≤ 127*B+124 ∧
    Con.ratBits (fanArea t m c y z) ≤ 236*B+235 :=
  ⟨Con.ratBits_of_height _ _ hy, Con.ratBits_of_height _ _ (point ht hm hc hy).2.2,
    Con.ratBits_of_height _ _ (linkArea ht hm hc hy hz)⟩

end Line

section Apex
open Apex

structure InputBound (B : Nat) (D : Apex.Input) : Prop where
  parent : SpatialHeight B D.parent
  area : Height B D.area
  lift : Height B D.height
  weights : ∀ i, Height B (D.weight i)

variable {D : Apex.Input}

theorem rotated {s : SpatialTriangle} (hs : SpatialHeight B s) (i : Fin 3) :
    SpatialHeight B (cyclic s i) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact ⟨hs.2.1, hs.2.2, hs.1⟩
  · exact ⟨hs.2.2, hs.1, hs.2.1⟩
  · exact hs

theorem InputBound.normal (h : InputBound B D) : Point3Height (9*B+5) D.normal :=
  rationalNormal_height h.parent h.area

theorem InputBound.pair (h : InputBound B D) (i : Fin 3) :
    Height (75*B+43) (D.R i) ∧ Height (75*B+43) (diagonal (D.r i) (D.e i)) := by
  have hr := height_div (height_mul h.area (h.weights i)) h.lift
  have he := sq3_height (spatial_sides_height (rotated h.parent i)).1
  have hx := height_div he (height_mul hr hr)
  have ha := height_mul hr (height_add height_two (height_div hx height_two))
  have sq := height_mul ha ha
  have den := height_mul height_two ha
  exact ⟨height_mono (height_div (height_sub sq he) den) (by omega),
    height_mono (height_div (height_add sq he) den) (by omega)⟩

theorem InputBound.total (h : InputBound B D) : Height (225*B+131) D.total :=
  height_mono (height_add (height_add (h.pair 0).1 (h.pair 1).1)
    (h.pair 2).1) (by omega)

theorem InputBound.lifted (h : InputBound B D) : Height (226*B+131) D.height' :=
  height_mono (height_div h.area h.total) (by omega)

theorem InputBound.weight (h : InputBound B D) (i : Fin 3) :
    Height (300*B+174) (D.weight' i) :=
  height_mono (height_div (h.pair i).1 h.total) (by omega)

theorem InputBound.areaOut (h : InputBound B D) (i : Fin 3) :
    Height (301*B+174) (D.doubled i) :=
  height_mono (height_mul h.lifted (h.pair i).2) (by omega)

private theorem coordinate (h : InputBound B D) {a b c n : Rat}
    (ha : Height B a) (hb : Height B b) (hc : Height B c) (hn : Height (9*B+5) n) :
    Height (1138*B+661) (D.weight' 0*a + D.weight' 1*b + D.weight' 2*c + D.height'*n) := by
  have u := height_mul (h.weight 0) ha
  have v := height_mul (h.weight 1) hb
  have w := height_mul (h.weight 2) hc
  have q := height_mul h.lifted hn
  exact height_mono (height_add (height_add (height_add u v) w) q) (by omega)

theorem InputBound.tip (h : InputBound B D) : Point3Height (1138*B+661) D.tip := by
  obtain ⟨a, b, c⟩ := h.parent
  have n := h.normal
  exact ⟨coordinate h a.1 b.1 c.1 n.1,
    coordinate h a.2.1 b.2.1 c.2.1 n.2.1,
    coordinate h a.2.2 b.2.2 c.2.2 n.2.2⟩

theorem InputBound.child (h : InputBound B D) (i : Fin 3) :
    SpatialHeight (1138*B+661) (D.child i) ∧ Height (301*B+174) (D.doubled i) := by
  have s := rotated h.parent i
  exact ⟨⟨point3_height_mono s.1 (by omega), point3_height_mono s.2.1 (by omega),
    h.tip⟩, h.areaOut i⟩

theorem InputBound.bits (h : InputBound B D) :
    Con.ratBits D.tip.x ≤ 1138*B+662 ∧ Con.ratBits D.tip.y ≤ 1138*B+662 ∧
    Con.ratBits D.tip.z ≤ 1138*B+662 ∧ ∀ i, Con.ratBits (D.doubled i) ≤ 301*B+175 :=
  ⟨Con.ratBits_of_height _ _ h.tip.1, Con.ratBits_of_height _ _ h.tip.2.1,
    Con.ratBits_of_height _ _ h.tip.2.2, fun i => Con.ratBits_of_height _ _ (h.areaOut i)⟩

def fromPoint (s : SpatialTriangle) (A : Rat) (P : Q3) : Apex.Input :=
  let n := rationalNormal (sideU s) (sideV s) A
  { parent := s
    area := A
    height := dot3 (sub3 P s.a) n
    weight := fun i =>
      let q := cyclic s i
      dot3 (cross3 (sub3 q.a P) (sub3 q.b P)) n / A }

theorem projected {s : SpatialTriangle} {A : Rat} {P : Q3}
    (hs : SpatialHeight B s) (ha : Height B A) (hp : Point3Height B P) :
    InputBound (52*B+32) (fromPoint s A P) := by
  have normal := rationalNormal_height hs ha
  have grow : B ≤ 52*B+32 := by omega
  refine ⟨⟨point3_height_mono hs.1 grow, point3_height_mono hs.2.1 grow,
    point3_height_mono hs.2.2 grow⟩, height_mono ha grow, ?_, ?_⟩
  · exact height_mono (dot3_height (sub3_height hp hs.1) normal) (by omega)
  · intro i
    have q := rotated hs i
    have area := cross3_height (sub3_height q.1 hp) (sub3_height q.2.1 hp)
    exact height_mono (height_div (dot3_height area normal) ha) (by omega)

theorem fanApex {t m c y z : Rat} {P : Q3}
    (ht : Height B t) (hm : Height B m) (hc : Height B c)
    (hy : Height (100*B+98) y) (hz : Height (100*B+98) z) (hp : Point3Height B P) :
    let s : SpatialTriangle := ⟨LineCorrection.L, LineCorrection.pt t m c y,
      LineCorrection.pt t m c z⟩
    let D := fromPoint s (LineCorrection.fanArea t m c y z) P
    let b := 52*(236*B+234)+32
    Con.ratBits D.tip.x ≤ 1138*b+662 ∧ Con.ratBits D.tip.y ≤ 1138*b+662 ∧
    Con.ratBits D.tip.z ≤ 1138*b+662 ∧ ∀ i, Con.ratBits (D.doubled i) ≤ 301*b+175 := by
  intro s D b
  have lo : Point3Height 0 LineCorrection.L := ⟨height_zero, height_zero, height_zero⟩
  have hs : SpatialHeight (236*B+234) s :=
    ⟨point3_height_mono lo (by omega), point3_height_mono (point ht hm hc hy) (by omega),
      point3_height_mono (point ht hm hc hz) (by omega)⟩
  have bound : InputBound b D :=
    projected hs (linkArea ht hm hc hy hz) (point3_height_mono hp (by omega))
  exact bound.bits

end Apex
end Bridge.BitSize
