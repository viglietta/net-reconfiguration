import Bridge.EmitFacetTest
import Bridge.HullBody
import ConvexUnfolding.Nets.Registered.EncodeW

namespace Bridge.Emit.Facet
open Complexity ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open BinaryTarget (FacetLabel candidates)
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg3 (encodeList_append)
open RationalArea (Q3)
open SectionF.RegisteredListFold (nthWord nthWord_polyTime nthWord_spec)
open SectionF.SupportingPlaneProgram (PointList RepresentsPoint normalW normalW_polyTime
  normalW_represents vdot vdot_polyTime vdot_represents supportingWord supportingWord_spec
  supportingWord_polyTime)
open SectionI.Reg (ratWord ratWord_represents lenW lenW_polyTime lenW_value)
open SectionI.Reg4 (normW normW_polyTime normW_ratWord)
open SectionI.Val (tri)

open SectionI.Reg (RepresentsFace ListRel RepresentsBody encW encW_spec encW_polyTime)
open SectionI.Interface (PhysicalBody)
open BinaryTarget (hullFacets supporting)

def row (w : Word) :=
  let f := secondWord w
  pairWords (lenW (firstWord f)) (pairWords (lenW (firstWord (secondWord f)))
    (pairWords (lenW (secondWord (secondWord f))) (area w)))

def emitFace (w : Word) := if (supports w).headD false then pairWords (row w) [] else []
def faces := concat emitFace (fun w => w) scan
def mesh (w : Word) := encW (pairWords w (faces w))

theorem row_poly : PolyTime row := by
  have s := polyTime_comp secondWord_polyTime secondWord_polyTime
  exact pair_poly (polyTime_comp (g:=lenW) lenW_polyTime
    (polyTime_comp firstWord_polyTime secondWord_polyTime))
    (pair_poly (polyTime_comp (g:=lenW) lenW_polyTime (polyTime_comp firstWord_polyTime s))
      (pair_poly (polyTime_comp (g:=lenW) lenW_polyTime (polyTime_comp secondWord_polyTime s))
        area_poly))

theorem emitFace_poly : PolyTime emitFace :=
  cond_poly supports_poly (pair_poly row_poly (const_poly [])) (const_poly [])

theorem faces_poly : PolyTime faces := concat_poly emitFace_poly polyTime_id scan_poly

theorem mesh_poly : PolyTime mesh :=
  polyTime_comp (g:=encW) encW_polyTime (pair_poly polyTime_id faces_poly)

def rows (xs : List Q3) (fs : List FacetLabel) :=
  fs.map (fun f => row (pairWords (points xs) (code f)))

private theorem emitted (xs : List Q3) (fs : List FacetLabel)
    (incl : ∀ f ∈ fs, f ∈ candidates xs.length) :
    fs.flatMap (fun f => emitFace (pairWords (points xs) (code f))) =
      encodeList (rows xs (fs.filter (supporting xs))) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.flatMap_cons,ih (fun g hg => incl g (List.mem_cons_of_mem _ hg)),emitFace,
      supports_spec xs f (incl f (by simp)),List.headD_cons,List.filter_cons]
    split
    · change encodeList [row (pairWords (points xs) (code f))] ++ _ = _
      rw [← encodeList_append]
      rfl
    · rfl

theorem extracted (xs : List Q3) (fs : List FacetLabel) (e : hullFacets xs = some fs) :
    (candidates xs.length).filter (supporting xs) = fs := by
  unfold hullFacets at e
  split at e
  · dsimp only at e
    split at e
    · exact Option.some.inj e
    · contradiction
  · contradiction

theorem faces_spec (xs : List Q3) (fs : List FacetLabel) (e : hullFacets xs = some fs) :
    faces (points xs) = encodeList (rows xs fs) := by
  have eq : scan (points xs) = encodeList ((candidates xs.length).map code) := by
    rw [points,scan_spec,List.length_map]
    rfl
  rw [faces,concat_spec _ _ _ _ _ eq,List.flatMap_map,
    emitted xs _ (fun _ h => h),extracted xs fs e]

theorem row_spec (xs : List Q3) (f : FacetLabel) (hf : f ∈ candidates xs.length)
    (a : Rat) (pos : 0 < a)
    (sq : a*a = tri (BinaryTarget.pointAt xs f.a) (BinaryTarget.pointAt xs f.b)
        (BinaryTarget.pointAt xs f.c)) :
    RepresentsFace (row (pairWords (points xs) (code f))) (f,a) := by
  rw [row,area_spec xs f hf a pos sq]
  simp only [secondWord_pair,code,firstWord_pair]
  exact ⟨_,_,_,_,rfl,(lenW_value _).trans (ones_length _),
    (lenW_value _).trans (ones_length _),(lenW_value _).trans (ones_length _),ratWord_represents _⟩

theorem list_spec (xs : List Q3) : ListRel RepresentsPoint (xs.map pointWord) xs := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .cons (represents x) ih

theorem rows_spec (xs : List Q3) (fs : List FacetLabel) (a : FacetLabel → Rat)
    (incl : ∀ f ∈ fs, f ∈ candidates xs.length)
    (ok : ∀ f ∈ fs, 0 < a f ∧ a f*a f = tri (BinaryTarget.pointAt xs f.a)
      (BinaryTarget.pointAt xs f.b) (BinaryTarget.pointAt xs f.c)) :
    ListRel RepresentsFace (rows xs fs) (fs.map fun f => (f,a f)) := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    have h := ok f (by simp)
    exact .cons (row_spec xs f (incl _ (by simp)) (a f) h.1 h.2)
      (ih (fun g hg => incl g (List.mem_cons_of_mem _ hg)) (fun g hg => ok g (List.mem_cons_of_mem _ hg)))

theorem mesh_spec (xs : List Q3) (fs : List FacetLabel) (a : FacetLabel → Rat)
    (e : hullFacets xs = some fs)
    (ok : ∀ f ∈ fs, 0 < a f ∧ a f*a f = tri (BinaryTarget.pointAt xs f.a)
      (BinaryTarget.pointAt xs f.b) (BinaryTarget.pointAt xs f.c)) :
    mesh (points xs) =
      SectionI.Reg.encodeData (PhysicalBody.mk xs (fs.map fun f => (f,a f))).data := by
  have incl : ∀ f ∈ fs, f ∈ candidates xs.length := by
    rw [← extracted xs fs e]
    exact fun _ h => (List.mem_filter.mp h).1
  rw [mesh,faces_spec xs fs e]
  apply encW_spec
  exact ⟨_,_,rfl,list_spec xs,rows_spec xs fs a incl ok⟩

theorem hull_spec {flags : Word} {xs : List Q3} {a : FacetLabel → Rat}
    (h : HullBody.Geometry flags xs a) :
    mesh (points xs) = HullBody.word flags xs a := by
  have e := h.labels_ok
  rw [HullBody.positions,HullBody.labels] at e
  exact mesh_spec xs _ a e (fun f hf => h.area_ok f (List.mem_mergeSort.mp hf))

end Bridge.Emit.Facet
