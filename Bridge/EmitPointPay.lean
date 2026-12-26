import Bridge.EmitAxisTransfer
import Bridge.EmitCrossRows

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Ext SectionI.PropW SectionI.TheoremT
open SectionI.Fib.FwdK SectionI.Fib.FwdB SectionI.Fib.H2W
open SectionJ.TheoremT.SourcePhase SectionK.ExteriorSAT SectionK.ExteriorGrid
open SectionK.ExteriorOverlap SectionC.DyadicBounds SingleCut
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 14000

def pick (s : Triangle Rat) (p : Q2) := slot ((corners3 s).idxOf p)

theorem location (s : Triangle Rat) (p : Q2) (m : p ∈ corners3 s) :
    corner s (pick s p) = p := by
  have h : (corners3 s).idxOf p < 3 := List.idxOf_lt_length_of_mem m
  have read (i : Fin 3) : corner s i = (corners3 s).getD i.val (0,0) := by
    rcases fin3_cases i with rfl|rfl|rfl <;> rfl
  rw [read]
  simp only [pick,slot,Nat.mod_eq_of_lt h,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem m),List.getElem_idxOf]
  rfl

private theorem signed (s : Triangle Rat) (d : Q2) (face : FaceVector s d) :
    ∃ k ∈ [0,1,2], ∃ sg ∈ [(-1:Rat),1], d = scale2 sg (edgeDir (corners3 s) k) := by
  obtain ⟨x,hx,y,hy,ne,rfl⟩ := face
  simp only [corners3,List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> try contradiction
  · exact ⟨0,by decide,1,by decide,by simp [edgeDir,corners3,scale2]⟩
  · exact ⟨2,by decide,-1,by decide,by apply Prod.ext <;> simp [edgeDir,corners3,scale2,sub2] <;> grind⟩
  · exact ⟨0,by decide,-1,by decide,by apply Prod.ext <;> simp [edgeDir,corners3,scale2,sub2] <;> grind⟩
  · exact ⟨1,by decide,1,by decide,by simp [edgeDir,corners3,scale2]⟩
  · exact ⟨2,by decide,1,by decide,by simp [edgeDir,corners3,scale2]⟩
  · exact ⟨1,by decide,-1,by decide,by apply Prod.ext <;> simp [edgeDir,corners3,scale2,sub2] <;> grind⟩

theorem supports_listed (s t : Triangle Rat) (p d : Q2)
    (hp : p ∈ corners3 s ∧ p ∈ corners3 t)
    (face : FaceVector s d ∨ FaceVector t d) (dir : SupportsDir s t d) :
    d ∈ axisDirections (corners3 s) (corners3 t) := by
  rcases face with left|right
  · obtain ⟨k,hk,sg,hsg,rfl⟩ := signed _ _ left
    exact supported_axis_mem s t p hp _ (by simp) k hk sg hsg dir
  · obtain ⟨k,hk,sg,hsg,rfl⟩ := signed _ _ right
    exact supported_axis_mem s t p hp _ (List.mem_cons_of_mem _ List.mem_cons_self) k hk sg hsg dir

abbrev Paid (ideal : Nat → Triangle Rat) (U : Nat → Fin 3 → Q2) (d : Rat) (i j : Nat) :=
  CertAny ideal U (AdmW 4) i j (radius 1854) d

variable {ideal : Nat → Triangle Rat}
    (ideal_positive : ∀ i, i < 1797 → Counterclockwise (ideal i))
    (ideal_grid : ∀ i, i < 1797 → ∀ r, Grid latticeDen (corner (ideal i) r))
    {U : Nat → Fin 3 → Q2} {d : Rat} {i j : Nat} {R : List Row}

include ideal_positive ideal_grid in
theorem point_paid (hi : i < 1797) (hj : j < 1797) (pos : 0 < d)
    (cl : classifyPair (corners3 (ideal i)) (corners3 (ideal j)) = .point R)
    (ok : Accepted d (value U i j) (.point R)) :
    Paid ideal U d i j ∨ Paid ideal U d j i := by
  obtain ⟨p,hp,hq,one,rfl⟩ := point_contact_shape _ _ _ cl
  obtain ⟨low,r,mem,good⟩ := ok
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  have x := ideal_positive i hi
  have y := ideal_positive j hj
  have supp := (supports_dir_iff _ _ v).mpr (axis_support _ _ x y v hv).2
  refine point_positive_cert ideal U i j (radius 1854) d _ grid_margin (AdmW 4)
    admissible (ideal_grid _ hi) (ideal_grid _ hj) x y (pick _ p) (pick _ p) p v
    (location _ _ hp) (location _ _ hq) supp ?_ (classified_only_point _ _ x y p one) ?_
  · exact Lean.Grind.Preorder.lt_of_lt_of_le pos good
  · intro e face dir positive
    exact low _ (List.mem_map.mpr ⟨e,supports_listed _ _ p e ⟨hp,hq⟩ face dir,rfl⟩) positive

end
end Bridge.Forward
