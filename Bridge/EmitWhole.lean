import Bridge.EmitExterior

namespace Bridge.Emit.Fixed
open Complexity ConvexUnfolding SectionI SingleCut GateInit RationalArea
open SectionI.Reg3 (encodeList_append)
noncomputable section
variable {p q H K : Word → Word}

def actual (I : Input) (p q H k : Nat) : Nat → Q3 :=
  Correct.positions I.2.problem p q (Con.squeezeOf k) fun v =>
    Val.scaleZ (Con.squeezeOf k) (FixedPhysical.point (N I) (J I) (T I) H k (v - N I))

def vertices (I : Input) (p q H k : Nat) : List Q3 :=
  (List.range (901+N I)).map (actual I p q H k)

theorem vertices_length (I : Input) (p q H k : Nat) :
    (vertices I p q H k).length = 901+N I := by
  rw [vertices,List.length_map,List.length_range]

theorem table (I : Input) (p q : Nat) (H K : Word → Word) :
    vertices I p q (lengthOf H I) (lengthOf K I) =
    (List.range (3+N I)).map (Correct.vertex I.2.problem p q (Con.squeezeOf (lengthOf K I))) ++
      externalTail (compressed H K I) := by
  rw [vertices,show 901+N I = 3+N I+898 by omega,List.range_add,List.map_append,List.map_map]
  have split {a b c e : List Q3} (l : a=b) (r : c=e) : a++c=b++e := by rw [l,r]
  refine split ?_ ?_
  · apply List.map_congr_left
    intro i hi
    have hit : i < 3+Padded.count I.2.problem := List.mem_range.mp hi
    rw [actual,Correct.positions,ite_eq_left hit]
  · unfold externalTail
    apply List.map_congr_left
    intro i _
    have hi : ¬ 3+N I+i < 3+Padded.count I.2.problem := by unfold N; omega
    rw [Function.comp_apply,actual,Correct.positions,ite_eq_right hi,show 3+N I+i-N I = 3+i by omega]
    rfl

def print (p q : Word → Word) (hp : PolyTime H) (hk : PolyTime K) (w : Word) :=
  Physical.moving p q (squeeze hk).run w ++ (physicalTail hp hk).run w

theorem print_poly (pp : PolyTime p) (pq : PolyTime q) (hp : PolyTime H) (hk : PolyTime K) :
    PolyTime (print p q hp hk) :=
  cat_poly (Physical.moving_poly pp pq (squeeze hk).poly) (physicalTail hp hk).poly

theorem print_spec (p q : Word → Word) (hp : PolyTime H) (hk : PolyTime K) (I : Input) {L : Nat}
    (fine : Chain.Precision I.2.problem (lengthOf p I) (lengthOf q I) L) :
    print p q hp hk (word I) =
      points (vertices I (lengthOf p I) (lengthOf q I) (lengthOf H I) (lengthOf K I)) := by
  rw [print,table,(physicalTail hp hk).spec]
  have e := Physical.moving_spec I.2 p q (squeeze hk).run fine ((squeeze hk).spec I)
  rw [show word I = NCLWord.encode I.2 by rfl,e]
  rw [points,points,points,List.map_append,encodeList_append]
  rfl

end
end Bridge.Emit.Fixed
