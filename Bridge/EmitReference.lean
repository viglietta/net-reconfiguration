import Bridge.EmitOrdered
import Bridge.ChainReading

namespace Bridge.Emit
open Complexity SingleCut ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open SectionC.DyadicBounds SectionC.SourcePlacement SectionC.SourceReferenceGradients
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList dropWord dropWord_polyTime dropWord_spec)
open SectionI.Reg (ratWord mapWith_spec)

open RationalArea (Q3)
open SectionI.Reg3 (encodeList_append)
open SectionC.SourceCurvatureCycle (origin port)
open Chain.Patch (vertex point)
variable {ι : Type} (d : Problem ι)

def roots := [origin,port,samplePoint (rootY,0)]

theorem root_table (p q : Nat) :
    (List.range (3+Padded.count d)).map (vertex d p q) =
      roots ++ (Sequence.order d).map (point d p q) := by
  rw [List.range_add,List.map_append,List.map_map]
  congr 1
  · apply List.ext_getElem (by simp [Sequence.length])
    intro i _ h
    have hi : i < (Sequence.order d).length := by simpa using h
    rw [List.getElem_map,List.getElem_map,List.getElem_range,Function.comp_apply,
      vertex,ite_eq_right (by omega : ¬ 3+i = 2),ite_eq_right (by omega : ¬ 3+i < 2)]
    rw [show 3+i-1 = i+2 by omega,Sequence.names]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

def externalTail (f : Nat → Q3) := (List.range 898).map (fun i => f (3+i))

theorem full_table (p q : Nat) (f : Nat → Q3) :
    (List.range (901+Padded.count d)).map (Chain.Patch.positions d (fun i => f (i-Padded.count d)) p q) =
      (roots ++ (Sequence.order d).map (point d p q)) ++ externalTail f := by
  rw [show 901+Padded.count d = 3+Padded.count d+898 by omega,
    List.range_add,List.map_append,List.map_map,← root_table]
  have split {a b c e : List Q3} (l : a=b) (r : c=e) : a++c=b++e := by rw [l,r]
  refine split ?_ ?_
  · apply List.map_congr_left
    intro i hi
    rw [Chain.Patch.positions,ite_eq_left (List.mem_range.mp hi)]
  · unfold externalTail
    apply List.map_congr_left
    intro i _
    rw [Function.comp_apply,Chain.Patch.positions,ite_eq_right (by omega : ¬ 3+Padded.count d+i < 3+Padded.count d)]
    rw [show 3+Padded.count d+i-Padded.count d = 3+i by omega]

def reference (p q : Word → Word) (f : Nat → Q3) (w : Word) :=
  points roots ++ insertion p q w ++ points (externalTail f)

theorem reference_poly {p q : Word → Word} (hp : PolyTime p) (hq : PolyTime q) (f : Nat → Q3) :
    PolyTime (reference p q f) :=
  cat_poly (cat_poly (const_poly _) (insertion_poly hp hq)) (const_poly _)

theorem reference_spec {n : Nat} (I : Instance n) (p q : Word → Word) {b : Nat}
    (fine : Chain.Precision I.problem (p (NCLWord.encode I)).length (q (NCLWord.encode I)).length b)
    (f : Nat → Q3) :
    reference p q f (NCLWord.encode I) =
      points ((List.range (901+Padded.count I.problem)).map
        (Chain.Patch.positions I.problem (fun i => f (i-Padded.count I.problem))
          (p (NCLWord.encode I)).length (q (NCLWord.encode I)).length)) := by
  rw [reference,insertion_spec I p q fine,full_table]
  simp only [points,List.map_append,encodeList_append]

end Bridge.Emit
