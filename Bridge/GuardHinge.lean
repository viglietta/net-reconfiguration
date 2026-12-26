import Bridge.GuardOrder
import ConvexUnfolding.Nets.TheoremT.ExteriorHinges

namespace Bridge.GuardHinge
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity
open RationalTreeDevelopment CanonicalTreeUnfolding ConnectedDevelopment
open SectionI SectionI.TheoremT SectionI.Fib.FwdA
open SectionJ.TheoremT.SourcePhase Strong.BodyFacets
open GuardOrder
noncomputable section
set_option maxHeartbeats 500000

variable {d : BinaryTarget.Data} {M : Mesh} {h : List Bool}
  (parsed : BinaryTarget.meshFromData d = some M) (valid : MeshValid M)

include parsed in
theorem injective (i : Nat) (hi : i < M.faces.length) (a b : Fin 3)
    (eq : label d i a = label d i b) : a = b := by
  have bound := label_bounds d M parsed _ (facet_mem d M parsed i hi)
  rcases MaskPermutation.fin3_cases a with rfl|rfl|rfl <;>
    rcases MaskPermutation.fin3_cases b with rfl|rfl|rfl <;>
    first | rfl | simp [label,labAt] at eq bound; omega

include parsed valid in
theorem endpoint {i : Nat} (hi : i < M.edges.length) {a b : Fin 3}
    (eq : label d (edgeAt M i).face0 a = label d (edgeAt M i).face1 b) :
    let e := edgeAt M i
    (a = e.left0 ∧ b = e.left1) ∨ (a = e.right0 ∧ b = e.right1) := by
  let e := edgeAt M i
  obtain ⟨x,y,ne,lr,_,l,r⟩ := valid.2.2 i hi
  have link := label_of_corner d M parsed _ _ x y
  by_cases al : a = e.left0
  · subst a
    exact .inl ⟨rfl,injective parsed _ y _ _ (eq.symm.trans (link _ _ l))⟩
  by_cases ar : a = e.right0
  · subst a
    exact .inr ⟨rfl,injective parsed _ y _ _ (eq.symm.trans (link _ _ r))⟩
  exfalso
  apply noTwin_of_mesh d M parsed _ _ x y ne
  intro u
  have full : u = e.left0 ∨ u = e.right0 ∨ u = a := by
    change e.left0 ≠ e.right0 at lr
    omega
  rcases full with rfl|rfl|rfl
  · exact ⟨_,l⟩
  · exact ⟨_,r⟩
  · refine ⟨b,?_⟩
    rw [corner_label _ _ parsed _ x,corner_label _ _ parsed _ y]
    exact congrArg (BinaryTarget.pointAt (BinaryTarget.points d)) eq

variable {L : Nat → Triangle Rat} {V : Nat → Fin 3 → Point Rat}

include parsed valid in
theorem agree (place : MaskGlued M h L) (speed : FieldGluedMask M h V)
    {i j : Nat} (edge : Adjacent M h i j) {a b : Fin 3}
    (eq : label d i a = label d j b) :
    corner (L i) a = corner (L j) b ∧ V i a = V j b := by
  obtain ⟨s,bound,bit,ends⟩ := edge
  have u := place s bound bit
  have v := speed s bound bit
  rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases endpoint parsed valid bound eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨u.1,v.1⟩
    · exact ⟨u.2,v.2⟩
  · rcases endpoint parsed valid bound eq.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨u.1.symm,v.1.symm⟩
    · exact ⟨u.2.symm,v.2.symm⟩

include parsed valid in
private theorem direct (separate : MaskOpposite M h L)
    {s : Nat} (bound : s < M.edges.length) (bit : h.getD s false = true)
    {a b c f : Fin 3} (ab : a ≠ b)
    (ac : label d (edgeAt M s).face0 a = label d (edgeAt M s).face1 c)
    (bf : label d (edgeAt M s).face0 b = label d (edgeAt M s).face1 f) :
    let i := (edgeAt M s).face0
    let j := (edgeAt M s).face1
    Opposite (corner (L i) a) (corner (L i) b)
      (corner (L i) (remaining a b)) (corner (L j) (remaining c f)) := by
  have sep := separate s bound bit
  rcases endpoint parsed valid bound ac with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases endpoint parsed valid bound bf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · contradiction
  · exact sep
  · intro i j
    rw [remaining_reverse,remaining_reverse (edgeAt M s).left1 (edgeAt M s).right1]
    exact opposite_endpoints_reverse _ _ _ _ sep
  · contradiction

include parsed valid in
theorem opposite (place : MaskGlued M h L) (speed : FieldGluedMask M h V)
    (separate : MaskOpposite M h L)
    {i j : Nat} (edge : Adjacent M h i j) {a b c f : Fin 3} (ab : a ≠ b) (cf : c ≠ f)
    (ac : label d i a = label d j c) (bf : label d i b = label d j f) :
    Opposite (corner (L j) c) (corner (L j) f)
      (corner (L i) (remaining a b)) (corner (L j) (remaining c f)) := by
  have x := (agree parsed valid place speed edge ac).1
  have y := (agree parsed valid place speed edge bf).1
  obtain ⟨s,bound,bit,ends⟩ := edge
  rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [←x,←y]
    exact direct parsed valid separate bound bit ab ac bf
  · exact opposite_symm _ _ _ _ (direct parsed valid separate bound bit cf ac.symm bf.symm)

end
end Bridge.GuardHinge
