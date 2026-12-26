import Bridge.ChainOuterFaces

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Fib.CT SectionI.Fib.CP
open SectionH.CountingExterior.ExteriorMesh SectionK.RootCutGeometry
open SectionJ.Labels (labelAt)
open SectionC.DyadicBounds SingleCut

noncomputable section
set_option maxHeartbeats 600000
variable {ι : Type} {d : Problem ι} {p q : Nat} {D : BinaryTarget.Data} {M : Mesh}
    {mask : List Bool} {H : Nat → Rat} {Lay : Nat → Triangle Rat}
    {a b c i y : Nat}

private theorem orient_turn (x y z : Point Rat) : orient y z x = orient x y z := by
  unfold orient
  grind

theorem cut_order (e : DF.dirIn (F0 i) a b = true) :
    ∃ k l r, Perm3 (k,l,r) ∧ labelAt (F0 i) k = a ∧ labelAt (F0 i) l = b ∧
      orient (G4.pt (labelAt (F0 i) k)) (G4.pt (labelAt (F0 i) l))
        (G4.pt (labelAt (F0 i) r)) = tableArea i := by
  simp only [DF.dirIn,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at e
  rcases e with (e|e)|e
  · exact ⟨0,1,2,by decide,e.1,e.2,rfl⟩
  · exact ⟨1,2,0,by decide,e.1,e.2,orient_turn _ _ _⟩
  · exact ⟨2,0,1,by decide,e.1,e.2,(orient_turn _ _ _).symm⟩

variable (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (route : RouteValid M mask (traversal M mask)) (up : Upper reg mask p q H Lay)
include reg route up

theorem outer_side (hi : i < 561) (e : DF.dirIn (F0 i) a b = true)
    (margin : 1/power 150 < tableArea i) :
    ∃ u, CutSide D M mask Lay (Holonomy.pos (points d p q H)) (outerAddr reg mask i)
      (fixed d a) (fixed d b) 150 u := by
  obtain ⟨k,l,r,⟨kl,lr,kr⟩,hk,hl,ha⟩ := cut_order e
  obtain ⟨o,inj,name⟩ := outer_order reg route i (by omega)
  have first := (name k).trans (congrArg (fixed d) hk)
  have second := (name l).trans (congrArg (fixed d) hl)
  have perm : Perm3 (o k,o l,o r) :=
    ⟨fun h => kl (inj k l h),fun h => lr (inj l r h),fun h => kr (inj k r h)⟩
  refine ⟨(o k,o l,o r),outer_bound reg route i (by omega),perm,first,second,
    (up i hi _).trans (congrArg _ first),(up i hi _).trans (congrArg _ second),?_⟩
  have at_corner (z : Fin 3) :
      corner (Lay (outerAddr reg mask i)) (o z) = G4.pt (labelAt (F0 i) z) := by
    rw [up i hi (o z),name,fixed_xy]
  simp only [area,at_corner,ha]
  exact Rat.le_of_lt margin

theorem cut_sides (V : Nat → Fin 3 → Point Rat) (external : Nat → List Nat)
    (hc : c = 0 ∨ c = 1 ∨ c = 2) (hy : y ∈ G4.candidates c) :
    let t := table d H V external (exteriorLookup reg mask)
    let ℓ := lf d D M mask t
    let P := Holonomy.pos (points d p q H)
    ℓ c (fixed d y) ≠ ℓ (fixed d y) c ∧
      ∃ u v, CutSide D M mask Lay P (ℓ c (fixed d y)) c (fixed d y) 150 u ∧
        CutSide D M mask Lay P (ℓ (fixed d y) c) (fixed d y) c 150 v := by
  intro t ℓ P
  obtain ⟨h,_,_,_,_,_,left,right⟩ := candidate_geometry 1 c y hc hy
  obtain ⟨_,_,i,hi,j,hj,ne⟩ := candidate_face_indices 1 c y hc hy
  have map1 := exterior_lookup reg mask H V external (a:=c) (b:=y) (.inr (by omega))
  have map2 := exterior_lookup reg mask H V external (a:=y) (b:=c) (.inl (by omega))
  obtain ⟨u,hu⟩ := outer_side reg route up i hi left
  obtain ⟨v,hv⟩ := outer_side reg route up j hj right
  rw [fixed_small d (show c < 3 by omega)] at map1 map2 hu hv
  change ℓ c (fixed d y) = _ at map1
  change ℓ (fixed d y) c = _ at map2
  rw [map1,map2]
  exact ⟨fun eq => ne (outer_inj reg route (by omega) (by omega) eq),u,v,hu,hv⟩

end
end Bridge.Chain.Cuts
