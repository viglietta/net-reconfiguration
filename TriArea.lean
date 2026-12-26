import TriCanonical

namespace Bridge.Tri
open ConvexUnfolding BinaryTarget SectionI.Reg
open Emit.Facet

private theorem recoveredFaces (xs : List RationalArea.Q3) (fs : List FaceCode)
    (incl : ∀ f ∈ fs, f.label ∈ candidates xs.length)
    (ok : ∀ f ∈ fs, 0 < f.area.value ∧ f.area.value*f.area.value =
      SectionI.Val.tri (pointAt xs f.a) (pointAt xs f.b) (pointAt xs f.c)) :
    ListRel RepresentsFace (rows xs (fs.map FaceCode.label))
      (fs.map fun f => (f.label, f.area.value)) := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    have h := ok f (by simp)
    exact .cons (row_spec xs f.label (incl _ (by simp)) _ h.1 h.2)
      (ih (fun g hg => incl g (List.mem_cons_of_mem _ hg))
        (fun g hg => ok g (List.mem_cons_of_mem _ hg)))

theorem recover {bits : Word} {d : Data} {M : MaskAdapter.Mesh} (h : parse bits = some d)
    (hm : meshFromData d = some M) :
    Emit.Facet.mesh (Emit.points (points d)) = bits := by
  obtain ⟨e,ok⟩ := (MeshValidationComplete.meshFromData_nonempty_iff d).mp ⟨M,hm⟩
  have incl : ∀ f ∈ d.faces, f.label ∈ candidates (points d).length := by
    intro f hf
    have mem : f.label ∈ faceLabels d := List.mem_map_of_mem hf
    rw [← extracted _ _ e] at mem
    exact (List.mem_filter.mp mem).1
  have u := canonicalSyntax h
  have recode : Emit.Facet.mesh (Emit.points (points d)) = encodeData (physical d).data := by
    rw [Emit.Facet.mesh,faces_spec _ _ e]
    apply encW_spec
    exact ⟨_,_,rfl,list_spec _,recoveredFaces _ _ incl
      (fun f hf => ⟨(ok f hf).1, (ok f hf).2.2⟩)⟩
  rw [recode, physical_data u.2, ← u.1]

end Bridge.Tri
