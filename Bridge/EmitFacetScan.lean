import Bridge.EmitGrid
import ConvexUnfolding.Input.BinaryTargetValidation

namespace Bridge.Emit.Facet
open Complexity ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open BinaryTarget (FacetLabel candidates)
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg3 (encodeList_append)
def code (f : FacetLabel) := pairWords (ones f.a) (pairWords (ones f.b) (ones f.c))
def codes (fs : List FacetLabel) := encodeList (fs.map code)

def record (w : Word) :=
  let a := secondWord (firstWord (firstWord w))
  let b := secondWord (firstWord w)
  let c := secondWord w
  if (b.drop a.length).headD false then
    if (c.drop b.length).headD false then
      pairWords (pairWords a (pairWords b c)) []
    else []
  else []

theorem record_poly : PolyTime record := by
  have a := polyTime_comp secondWord_polyTime (polyTime_comp firstWord_polyTime firstWord_polyTime)
  have b := polyTime_comp secondWord_polyTime firstWord_polyTime
  have c := secondWord_polyTime
  exact cond_poly (drop_poly b a) (cond_poly (drop_poly c b)
    (pair_poly (pair_poly a (pair_poly b c)) (const_poly [])) (const_poly [])) (const_poly [])

private theorem more (a b : Nat) : ((ones b).drop (ones a).length).headD false = decide (a<b) := by
  rw [ones_length,ones,List.drop_replicate]
  cases e : b-a with
  | zero => rw [decide_eq_false (by omega : ¬a<b)]; rfl
  | succ i => rw [decide_eq_true (by omega : a<b),List.replicate_succ]; rfl

theorem record_spec (w : Word) (a b c : Nat) :
    record (pairWords (pairWords (pairWords w (ones a)) (ones b)) (ones c)) =
      if a<b ∧ b<c then codes [⟨a,b,c⟩] else [] := by
  simp only [record,firstWord_pair,secondWord_pair,more,decide_eq_true_eq]
  by_cases h : a<b <;> by_cases k : b<c <;> simp [h,k] <;> rfl

def inner (w : Word) := concat record (fun v => v) (fun v => firstWord (firstWord v)) w
def middle (w : Word) := concat inner (fun v => v) firstWord w
def scan (w : Word) := concat middle (fun v => v) (fun v => v) (indices w)

theorem inner_poly : PolyTime inner :=
  concat_poly record_poly polyTime_id (polyTime_comp firstWord_polyTime firstWord_polyTime)
theorem middle_poly : PolyTime middle := concat_poly inner_poly polyTime_id firstWord_polyTime
theorem scan_poly : PolyTime scan :=
  polyTime_comp (g:=concat middle (fun v => v) (fun v => v))
    (concat_poly middle_poly polyTime_id polyTime_id) indices_poly

theorem codes_append (as bs : List FacetLabel) : codes (as++bs) = codes as ++ codes bs := by
  rw [codes,List.map_append,encodeList_append]; rfl

private theorem packed {X : Type} (xs : List X) (g : X → List FacetLabel) :
    xs.flatMap (fun x => codes (g x)) = codes (xs.flatMap g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.flatMap_cons,ih,codes_append]

def choices (a b : Nat) (cs : List Nat) :=
  ((cs.filter fun c => decide (a<b ∧ b<c)).map fun c => (⟨a,b,c⟩ : FacetLabel))

theorem inner_spec (m a b : Nat) :
    inner (pairWords (pairWords (encodeList ((List.range m).map ones)) (ones a)) (ones b)) =
      codes (choices a b (List.range m)) := by
  rw [inner,concat_spec _ _ _ _ ((List.range m).map ones) (by rw [firstWord_pair,firstWord_pair]),
    List.flatMap_map]
  simp only [record_spec]
  generalize List.range m = cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons,ih]
    by_cases h : a<b ∧ b<c
    · rw [ite_eq_left h,←codes_append]
      simp [choices,h]
    · rw [ite_eq_right h,List.nil_append]
      simp [choices,h]

theorem middle_spec (m a : Nat) :
    middle (pairWords (encodeList ((List.range m).map ones)) (ones a)) =
      codes ((List.range m).flatMap fun b => choices a b (List.range m)) := by
  rw [middle,concat_spec _ _ _ _ ((List.range m).map ones) (firstWord_pair _ _),List.flatMap_map]
  simp only [inner_spec,packed]

theorem scan_spec (xs : List Word) :
    scan (encodeList xs) = codes (candidates xs.length) := by
  rw [scan,indices_spec,concat_spec _ _ _ _ _ rfl,List.flatMap_map]
  simp only [middle_spec,packed]
  rfl

end Bridge.Emit.Facet
