import Bridge.DilateHull
import Bridge.EmitRatSum

namespace Bridge.Integral
open ConvexUnfolding RationalArea SectionI Val
open BinaryTarget (pointAt FacetLabel)
open SectionI.Reg3 (prodL prodL_pos dvd_prodL)

def Z (q : Rat) : Prop := ∃ z : Int, q = (z : Rat)
def Grid (v : Q3) : Prop := Z v.x ∧ Z v.y ∧ Z v.z

def Lattice (d : BinaryTarget.Data) : Prop :=
  (∀ v ∈ BinaryTarget.points d, Grid v) ∧
  (∀ f ∈ d.faces, ∃ a : Int, f.area.value = 2 * (a : Rat))

def IntegerMesh (bits : Complexity.Word) : Prop :=
  ∃ d M, BinaryTarget.parse bits = some d ∧
    BinaryTarget.meshFromData d = some M ∧ Lattice d

theorem Z.sub {x y : Rat} (a : Z x) (b : Z y) : Z (x-y) := by
  obtain ⟨n,rfl⟩ := a
  obtain ⟨m,rfl⟩ := b
  exact ⟨n-m,(Rat.intCast_sub n m).symm⟩

theorem Z.add {x y : Rat} (a : Z x) (b : Z y) : Z (x+y) := by
  obtain ⟨n,rfl⟩ := a
  obtain ⟨m,rfl⟩ := b
  exact ⟨n+m,(Rat.intCast_add n m).symm⟩

theorem Z.mul {x y : Rat} (a : Z x) (b : Z y) : Z (x*y) := by
  obtain ⟨n,rfl⟩ := a
  obtain ⟨m,rfl⟩ := b
  exact ⟨n*m,(Rat.intCast_mul n m).symm⟩

theorem Z.sqrt {x : Rat} (a : Z (x*x)) : Z x := by
  obtain ⟨n,h⟩ := a
  rw [show x*x = x^2 by grind] at h
  have e := congrArg Rat.den h
  simp only [Rat.den_pow,Rat.den_intCast,Nat.pow_eq_one] at e
  have d : x.den = 1 := e.resolve_right (by decide)
  refine ⟨x.num,?_⟩
  have r := Rat.mkRat_self x
  rw [d,Rat.mkRat_eq_div] at r
  simpa [Rat.div_def,show (1:Rat)⁻¹ = 1 by decide +kernel] using r.symm

theorem Grid.sub {p q : Q3} (a : Grid p) (b : Grid q) : Grid (sub3 p q) :=
  ⟨a.1.sub b.1,a.2.1.sub b.2.1,a.2.2.sub b.2.2⟩

theorem Grid.cross {p q : Q3} (a : Grid p) (b : Grid q) : Grid (cross3 p q) :=
  ⟨(a.2.1.mul b.2.2).sub (a.2.2.mul b.2.1),
   (a.2.2.mul b.1).sub (a.1.mul b.2.2),
   (a.1.mul b.2.1).sub (a.2.1.mul b.1)⟩

theorem Grid.square {p : Q3} (a : Grid p) : Z (sq3 p) :=
  ((a.1.mul a.1).add (a.2.1.mul a.2.1)).add (a.2.2.mul a.2.2)

def coords (p : Q3) := [p.x,p.y,p.z]
def denominator (v : List Q3) := prodL ((v.flatMap coords).map Rat.den)
def factor (v : List Q3) : Rat := 2*(denominator v : Rat)

theorem positive (v : List Q3) : 0 < factor v := by
  apply Rat.mul_pos (by decide +kernel : (0:Rat)<2)
  apply Rat.natCast_pos.mpr
  apply prodL_pos
  intro n hn
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hn
  exact q.den_pos

theorem clear {v : List Q3} {p : Q3} (hp : p ∈ v) : Grid (scale3 (denominator v : Rat) p) := by
  have integer (q : Rat) (hq : q ∈ coords p) : Z ((denominator v : Rat)*q) := by
    have dv : q.den ∣ denominator v :=
      dvd_prodL _ _ (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨p,hp,hq⟩))
    rw [Rat.mul_comm,← Emit.Q.scaled q _ dv]
    exact Z.sub ⟨Int.ofNat _,rfl⟩ ⟨Int.ofNat _,rfl⟩
  exact ⟨integer p.x (by simp [coords]),integer p.y (by simp [coords]),
    integer p.z (by simp [coords])⟩

theorem integer_point {v : List Q3} {p : Q3} (hp : p ∈ v) : Grid (scale3 (factor v) p) := by
  have i := clear hp
  have z : Z 2 := ⟨2,rfl⟩
  simp only [factor,scale3,Grid,Rat.mul_assoc]
  exact ⟨z.mul i.1,z.mul i.2.1,z.mul i.2.2⟩

theorem integer_area {v : List Q3} {a : Rat} {i j k : Nat}
    (h : a*a = tri (pointAt v i) (pointAt v j) (pointAt v k)) :
    ∃ z : Int, factor v * factor v * a = 2 * (z : Rat) := by
  let D := (denominator v : Rat)
  have atGrid (x : Nat) : Grid (pointAt (v.map (scale3 D)) x) := by
    rw [Dilate.pointAt_eq,pointAt,List.getD]
    cases eq : v[x]? with
    | none => simp [Grid,scale3,Z]; exact ⟨0,rfl⟩
    | some y => exact clear (List.mem_of_getElem? eq)
  have sq := (((atGrid j).sub (atGrid i)).cross ((atGrid k).sub (atGrid i))).square
  change Z (tri _ _ _) at sq
  rw [Dilate.tri_scaled,← h,show D*D*(D*D)*(a*a) = D*D*a*(D*D*a) by grind] at sq
  obtain ⟨z,ze⟩ := sq.sqrt
  refine ⟨2*z,?_⟩
  rw [Rat.intCast_mul,← ze]
  change 2*D*(2*D)*a = 2*((2:Rat)*(D*D*a))
  grind

theorem lattice {flags : List Bool} {v : List Q3} {a : FacetLabel → Rat}
    (g : HullBody.Geometry flags v a) :
    Lattice (HullBody.data flags (v.map (scale3 (factor v))) (fun f => factor v*factor v*a f)) := by
  constructor
  · rw [HullBody.positions]
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact integer_point hx
  · intro fc hf
    change fc ∈ (((HullBody.sorted flags).map fun f => (f,factor v*factor v*a f)).map
      fun u => (⟨u.1.a,u.1.b,u.1.c,Interface.ratCode u.2⟩ : BinaryTarget.FaceCode)) at hf
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hf
    obtain ⟨f,member,rfl⟩ := List.mem_map.mp mem
    rw [ratCode_value]
    exact integer_area (g.area_ok _ (List.mem_mergeSort.mp member)).2

end Bridge.Integral
