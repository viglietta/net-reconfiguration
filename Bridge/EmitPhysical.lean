import Bridge.EmitCorrected
import Bridge.EmitReference

namespace Bridge.Emit.Physical
open Complexity SingleCut ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open SectionC.DyadicBounds SectionC.SourcePlacement SectionC.SourceReferenceGradients
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList dropWord dropWord_polyTime dropWord_spec)
open SectionI.Reg (ratWord mapWith_spec)
open RationalArea (Q3)
open Padded (Point)
open Chain.Patch (point mark window)

open SectionI.Reg3 (encodeList_append)
variable {p q t : Word → Word}

def context (p q t : Word → Word) (w : Word) :=
  pairWords (t w) (pairWords (pairWords (sample (0,0)) (line p q w)) (stage p q w))

def entry (w : Word) :=
  let ctx := firstWord w
  let i := secondWord w
  packet (firstWord ctx) (dropWord (pairWords (firstWord (secondWord ctx)) i))
    (secondWord (columnEntry (pairWords (secondWord (secondWord ctx)) i)))

def inserted (p q t : Word → Word) := concat entry (context p q t) indicesOfColumn

theorem context_poly (hp : PolyTime p) (hq : PolyTime q) (ht : PolyTime t) :
    PolyTime (context p q t) :=
  pair_poly ht (pair_poly (pair_poly (const_poly _) (line_poly hp hq)) (stage_poly hp hq))

theorem entry_poly : PolyTime entry := by
  have s := polyTime_comp secondWord_polyTime firstWord_polyTime
  exact packet_poly (polyTime_comp firstWord_polyTime firstWord_polyTime)
    (polyTime_comp (g:=dropWord) dropWord_polyTime
      (pair_poly (polyTime_comp firstWord_polyTime s) secondWord_polyTime))
    (polyTime_comp secondWord_polyTime (polyTime_comp (g:=columnEntry) columnEntry_poly
      (pair_poly (polyTime_comp secondWord_polyTime s) secondWord_polyTime)))

theorem inserted_poly (hp : PolyTime p) (hq : PolyTime q) (ht : PolyTime t) :
    PolyTime (inserted p q t) :=
  concat_poly entry_poly (context_poly hp hq ht) indicesOfColumn_poly

theorem entry_spec {ι : Type} (d : Problem ι) (p q : Word) {b : Nat}
    (fine : Chain.Precision d p.length q.length b) (s : Rat)
    (pre : List (Point d)) (v : Point d) (post : List (Point d))
    (e : Chain.column d = pre ++ v::post) :
    let xs := samples (Chain.Patch.line d p.length q.length)
    let info := setup p q (ratWord (Chain.unit d)) xs (false::Sequence.flags d)
    entry (pairWords (pairWords (ratWord s) (pairWords (pairWords (sample (0,0)) xs) info))
        (ones pre.length)) =
      points ((Chain.Patch.emit d v).map (Correct.point d p.length q.length s)) := by
  have ok := packet_spec d s fine v (by rw [e]; simp)
  rw [shifted,Chain.Patch.idx d pre post v e] at ok
  simp only [entry,firstWord_pair,secondWord_pair,columnEntry_spec d p q fine pre v post e]
  rw [← samples_cons,drop_samples]
  exact ok

theorem inserted_spec {n : Nat} (I : Instance n) (p q t : Word → Word) {b : Nat}
    (fine : Chain.Precision I.problem (p (NCLWord.encode I)).length (q (NCLWord.encode I)).length b)
    {s : Rat} (ht : t (NCLWord.encode I) = ratWord s) :
    inserted p q t (NCLWord.encode I) =
      points ((Sequence.order I.problem).map (Correct.point I.problem
        (p (NCLWord.encode I)).length (q (NCLWord.encode I)).length s)) := by
  have ix : indicesOfColumn (NCLWord.encode I) =
      encodeList ((List.range (Chain.column I.problem).length).map ones) := by
    rw [indicesOfColumn,flags_spec,List.singleton_append,← (Chain.Patch.schedule I.problem).1,
      List.length_map,range_spec]
  rw [inserted,concat_spec _ _ _ _ _ ix,List.flatMap_map,context,ht,stage,flags_spec,
    List.singleton_append,unit_spec,line_spec I p q fine,← (Chain.Patch.schedule I.problem).2]
  exact concat_ordered _ _ _ _ (entry_spec I.problem _ _ fine s)

theorem root_table {ι : Type} (d : Problem ι) (p q : Nat) (s : Rat) :
    (List.range (3+Padded.count d)).map (Correct.vertex d p q s) =
      roots ++ (Sequence.order d).map (Correct.point d p q s) := by
  rw [List.range_add,List.map_append,List.map_map]
  congr 1
  apply List.ext_getElem (by simp [Sequence.length])
  intro i _ h
  have hi : i < (Sequence.order d).length := by simpa using h
  rw [List.getElem_map,List.getElem_map,List.getElem_range,Function.comp_apply,
    Correct.vertex,ite_eq_right (by omega : ¬ 3+i = 2),ite_eq_right (by omega : ¬ 3+i < 2)]
  rw [show 3+i-1 = i+2 by omega,Sequence.names]
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

def moving (p q t : Word → Word) (w : Word) := points roots ++ inserted p q t w

theorem moving_poly (hp : PolyTime p) (hq : PolyTime q) (ht : PolyTime t) :
    PolyTime (moving p q t) :=
  cat_poly (const_poly _) (inserted_poly hp hq ht)

theorem moving_spec {n : Nat} (I : Instance n) (p q t : Word → Word) {b : Nat}
    (fine : Chain.Precision I.problem (p (NCLWord.encode I)).length (q (NCLWord.encode I)).length b)
    {s : Rat} (ht : t (NCLWord.encode I) = ratWord s) :
    moving p q t (NCLWord.encode I) =
      points ((List.range (3+Padded.count I.problem)).map (Correct.vertex I.problem
        (p (NCLWord.encode I)).length (q (NCLWord.encode I)).length s)) := by
  rw [moving,inserted_spec I p q t fine ht,root_table,points,points,points,
    List.map_append,encodeList_append]

end Bridge.Emit.Physical
