import Bridge.EmitHinges

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment CanonicalTreeUnfolding ConnectedDevelopment
open SectionI SectionI.Ext SectionI.TheoremT SectionI.Fib SectionI.Fib.FwdA
open SectionJ.Registered SectionJ.TheoremT SectionJ.TheoremT.SourcePhase SectionJ.Development
open SectionH.CountingExterior.ExteriorMesh SectionH.CountingExterior.ExteriorDecode
open SingleCut Chain.Cuts

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 750000
variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}

abbrev edge := ModelAdj CanB.footP 1 CanB.e0

theorem limits {i j : Nat} (adj : edge i j) : i < 1797 ∧ j < 1797 := by
  obtain ⟨h,mem,e⟩ := adj
  obtain ⟨hf,hg⟩ := selectedHinges_faces _ _ _ h mem
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by assumption,by assumption⟩

theorem on_ideal {i j : Nat} {a c : Fin 3} (eq : mark i a = mark j c) :
    corner (ideal i) a = corner (ideal j) c := by
  rw [ideal,nominal_corner_table,nominal_corner_table]
  exact congrArg (lP CanB.footP 1 atlas) eq

theorem chosen_corners (e : Nat × Nat × (Nat × Nat)) (he : e ∈ joints) :
    ∃ a b c d : Fin 3, a ≠ b ∧ c ≠ d ∧
      mark e.1 a = mark e.2.1 c ∧ mark e.1 b = mark e.2.1 d ∧
      Opposite (corner (ideal e.1) a) (corner (ideal e.1) b)
        (corner (ideal e.1) (remaining a b)) (corner (ideal e.2.1) (remaining c d)) := by
  obtain ⟨x,hx,_,np,rfl⟩ := mem_selectedHinges _ _ _ _ he
  obtain ⟨⟨a,b,ha,hb,ab,l₁,l₂⟩,⟨c,d,hc,hd,cd,r₁,r₂⟩⟩ :=
    Ext.hinge_corners CanB.footP 1 CanB.e0 CanB.decode_e0 _ he
  let u : Fin 3 := ⟨a,ha⟩
  let v : Fin 3 := ⟨b,hb⟩
  let w : Fin 3 := ⟨c,hc⟩
  let y : Fin 3 := ⟨d,hd⟩
  have ac : mark (I0 x).1 u = mark (I0 x).2 w := by
    rw [mark,mark,labelAt_HGTcorner,labelAt_HGTcorner]
    exact l₁.trans r₁.symm
  have bd : mark (I0 x).1 v = mark (I0 x).2 y := by
    rw [mark,mark,labelAt_HGTcorner,labelAt_HGTcorner]
    exact l₂.trans r₂.symm
  have ne : u ≠ v := fun h => ab (congrArg Fin.val h)
  have nj : w ≠ y := fun h => cd (congrArg Fin.val h)
  exact ⟨u,v,w,y,ne,nj,ac,bd,
    nominal_hinge_opposite _ _ _ canonical_footprint CanB.decode_e0 x hx np u v w y ne nj ac bd⟩

namespace Scene
variable (z : Scene I reg p q H C A k f mask)

theorem placement {L : Nat} (fine : Chain.Precision I.problem p q L)
    (ready : Canonical reg mask) (i : Nat) (hi : i < 1797) :
    z.localRef i = ideal i := by
  obtain ⟨r,hr,path⟩ := decoded_model_reach CanB.footP 1 (by decide) CanB.e0 CanB.decode_e0 i hi
  refine hinge_graph_unique edge z.localRef ideal (bridgeFace r) (z.port fine ready r hr)
    (fun _ j h => z.intrinsic j (limits h).2) ?_ i path
  rintro u v ⟨e,he,uv⟩
  obtain ⟨a,b,c,d,ab,cd,ac,bd,idealOpp⟩ := chosen_corners e he
  obtain ⟨hf,hg⟩ := selectedHinges_faces _ _ _ _ he
  have adj := next_external ready he
  have x := (z.agree hf hg adj ac).1
  have y := (z.agree hf hg adj bd).1
  have opp := z.opposite hf hg adj ab cd ac bd
  have eit := on_ideal ac
  have eju := on_ideal bd
  rcases uv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [eit,eju] at idealOpp
    exact ⟨a,b,c,d,cd,x,y,eit,eju,opp,idealOpp⟩
  · rw [← x,← y] at opp
    exact ⟨c,d,a,b,ab,x.symm,y.symm,eit.symm,eju.symm,opposite_symm _ _ _ _ opp,
      opposite_symm _ _ _ _ idealOpp⟩

end Scene
end
end Bridge.Forward
