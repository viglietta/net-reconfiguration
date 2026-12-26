import Bridge.DilateNet
import Bridge.HullBody

namespace Bridge.Dilate
open ConvexUnfolding MaskAdapter RationalArea SectionI Val
open BinaryTarget (FacetLabel pointAt parseMesh meshFromData spatialFace)
open HullBody (data word sorted positions labels Geometry)

theorem pointAt_eq (d : Rat) (vs : List Q3) (i : Nat) :
    pointAt (vs.map (scale3 d)) i = scale3 d (pointAt vs i) := by
  simp only [pointAt,List.getD,List.getElem?_map]
  cases vs[i]? with
  | none => simp [scale3]
  | some a => rfl

theorem cross_scaled (d : Rat) (p q : Q3) :
    cross3 (scale3 d p) (scale3 d q) = scale3 (d*d) (cross3 p q) := by
  simp only [cross3,scale3]
  congr 1 <;> grind

theorem orient_scaled (d : Rat) (vs : List Q3) (a b c x : Nat) :
    ori (vs.map (scale3 d)) a b c x = d*d*d*ori vs a b c x := by
  simp only [ori,Val.orient,det3,pointAt_eq,sub_scaled,cross_scaled]
  unfold dot3 scale3
  grind

theorem tri_scaled (d : Rat) (vs : List Q3) (a b c : Nat) :
    Val.tri (pointAt (vs.map (scale3 d)) a) (pointAt (vs.map (scale3 d)) b)
      (pointAt (vs.map (scale3 d)) c) =
      d*d*(d*d)*Val.tri (pointAt vs a) (pointAt vs b) (pointAt vs c) := by
  simp only [Val.tri,pointAt_eq,sub_scaled,cross_scaled,square_scaled]

variable {flags : List Bool} {vs : List Q3} {A : FacetLabel → Rat} {d : Rat}

theorem geometry (hd : 0 < d) (g : Geometry flags vs A) :
    Geometry flags (vs.map (scale3 d)) (fun f => d*d*A f) := by
  have pos := Rat.mul_pos (Rat.mul_pos hd hd) hd
  refine ⟨by rw [List.length_map,g.size],?_,?_⟩
  · intro f hf
    simp only [StrictTri,orient_scaled,List.length_map]
    rcases g.strict f hf with p | p
    · exact .inl fun x a b c e => Rat.mul_pos pos (p x a b c e)
    · right
      intro x a b c e
      have q := p x a b c e
      have t := Rat.mul_pos pos (show 0 < -ori vs f.a f.b f.c x by grind)
      grind
  · intro f hf
    obtain ⟨posA,sq⟩ := g.area_ok f hf
    refine ⟨Rat.mul_pos (Rat.mul_pos hd hd) posA,?_⟩
    rw [tri_scaled,← sq]
    grind

theorem face_table {M : Mesh} (p : meshFromData (data flags vs A) = some M) :
    M.faces = (sorted flags).map fun f =>
      (⟨⟨pointAt vs f.a,pointAt vs f.b,pointAt vs f.c⟩,A f⟩ : Face) := by
  rw [(HullEdgeIncidence.meshFromData_decomposition _ _ p).2.1,positions]
  change (((sorted flags).map fun f => (f,A f)).map
    fun r => (⟨r.1.a,r.1.b,r.1.c,Interface.ratCode r.2⟩ : BinaryTarget.FaceCode)).map
    (spatialFace vs) = _
  simp only [List.map_map,Function.comp_def,spatialFace,ratCode_value]

theorem table {M N : Mesh} (p : meshFromData (data flags vs A) = some M)
    (q : meshFromData (data flags (vs.map (scale3 d)) (fun f => d*d*A f)) = some N) :
    N = mesh d M := by
  have ep := (HullEdgeIncidence.meshFromData_decomposition _ _ p).2.2.1
  have eq := (HullEdgeIncidence.meshFromData_decomposition _ _ q).2.2.1
  rw [labels] at ep eq
  have ee : N.edges = M.edges := Option.some.inj (eq.symm.trans ep)
  have ef : N.faces = M.faces.map (facet d) := by
    rw [face_table p,face_table q]
    simp only [List.map_map,Function.comp_def,pointAt_eq,facet,spatial]
  exact (show N = (⟨N.faces,N.edges⟩ : Mesh) from rfl).trans (by rw [ef,ee]; rfl)

theorem parse_scaled {M : Mesh} (hd : 0 < d) (g : Geometry flags vs A)
    (p : parseMesh (word flags vs A) = some M) :
    parseMesh (word flags (vs.map (scale3 d)) (fun f => d*d*A f)) = some (mesh d M) := by
  obtain ⟨N,q,b⟩ := (geometry hd g).accepted
  rw [parseMesh,HullBody.parsed] at p
  rw [table p b.mesh] at q
  exact q

end Bridge.Dilate
