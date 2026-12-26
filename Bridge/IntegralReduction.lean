import Bridge
import Bridge.IntegralProgram

namespace Bridge.Integral
open Complexity ConvexUnfolding SingleCut
open Emit.Fixed (word standard drawing)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000

def writeMesh (w : Word) := body (standard.constructor w)

theorem writeMesh_poly : PolyTime writeMesh :=
  polyTime_comp (g:=body) body_poly standard.constructor_poly

def compile := Emit.assemble writeMesh (Emit.info standard.writeMesh)

theorem compile_poly : PolyTime compile :=
  Emit.assemble_poly writeMesh_poly (Emit.info_poly standard.writeMesh_poly)

theorem mesh_transfer (i : NCLWord.Input) :
    Transfer (standard.writeMesh (word i)) (writeMesh (word i)) := by
  have near := (standard.metric i).hull
  have len := Chart.length i.2 (standard.p i) (standard.q i) (standard.H i)
  have exactTable := HullTriangles.geometry _ _ _ _ (near.same.trans len)
    (standard.supports i) (standard.areas i)
  rw [writeMesh,Emit.Fixed.Tuning.writeMesh,standard.constructor_spec]
  exact transfer exactTable

variable {old new : Word} {m : Nat}

theorem Transfer.net (t : Transfer old new) (r : Rule) (x : Masks.Mask m) :
    Net Rat r old x ↔ Net Rat r new x := by
  rw [← net_iff Rat,← net_iff Rat,t.eq m r]

theorem Transfer.reachable (t : Transfer old new) (r : Rule) (x y : Masks.Mask m)
    (h : Net Rat .strict old x) :
    Binary.language r (Binary.instanceWord old x y) ↔
    Binary.language r (Binary.instanceWord new x y) := by
  obtain ⟨M,p,size,_⟩ := h
  obtain ⟨d,_,q⟩ := t.scaled
  rw [Binary.on_mesh r p size,Binary.on_mesh r (q M p) size,connected,connected,t.eq m r]

theorem compile_spec (i : NCLWord.Input)
    (data : Assembled.Data i.2 (standard.writeMesh (word i))) :
    compile (word i) = Installed.pair i.2 (writeMesh (word i)) (Assembled.rows i.2 _ data) := by
  obtain ⟨d,_,p⟩ := (mesh_transfer i).scaled
  exact Emit.assemble_spec _ _ i.2 _ _ rfl
    (Emit.info_spec standard.writeMesh i.2 data.body rfl data.read)
    (BinaryTarget.parseMesh_edge_bound _ (Dilate.mesh (d:Rat) data.mesh) (p _ (Assembled.parsed _ _ data)))

def IntegerPair (w : Word) : Prop :=
  ∃ (k : Nat) (bits : Word) (a z : Masks.Mask k),
    w = Binary.instanceWord bits a z ∧ IntegerMesh bits ∧
    Net Rat .strict bits a ∧ Net Rat .strict bits z

theorem transfer_pair {n m : Nat} {I : Instance n} (t : Transfer old new)
    (a : Installed.Rows I m) (geom : Realization I (Installed.model I old a) old) :
    IntegerPair (Installed.pair I new a) ∧ ∀ r, Binary.language r (Installed.pair I new a) ↔
      I.canReverse := by
  let b := Installed.model I old a
  obtain ⟨first,last,ok⟩ := from_coordinates I b _ geom
  change IntegerPair (Binary.instanceWord new (b.endpoint I.initial) (b.endpoint I.final)) ∧
    ∀ r, Binary.language r (Binary.instanceWord new (b.endpoint I.initial) (b.endpoint I.final)) ↔
      I.canReverse
  exact ⟨⟨_,_,_,_,rfl,t.grid,(t.net _ _).mp first,(t.net _ _).mp last⟩,
    fun r => (t.reachable r _ _ first).symm.trans (ok r)⟩

theorem integer_output (i : NCLWord.Input) :
    IntegerPair (compile (word i)) ∧ ∀ r, Binary.language r (compile (word i)) ↔ i.2.canReverse := by
  obtain ⟨data⟩ := standard.compiled_data i (drawing i)
  rw [compile_spec i data]
  exact transfer_pair (mesh_transfer i) _ (Installed.realize i.2 _ _ (Assembled.install i.2 _ data))

theorem reduction (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ f : Word → Word, PolyTime f ∧ ∀ w, IntegerPair (f w) ∧
      ∀ r : Rule, A w ↔ Binary.language r (f w) := by
  obtain ⟨i,time,ok⟩ := TwoRows.signed_hard A h
  refine ⟨_,compile_poly.comp time,?_⟩
  intro w
  obtain ⟨nets,result⟩ := integer_output (i w)
  exact ⟨nets,fun r => (ok w).trans (result r).symm⟩

theorem complete (r : Rule) :
    TapeSpace.InPSPACE (Binary.language r) ∧
      ∀ A : Language, TapeSpace.InPSPACE A →
        ∃ f : Word → Word, PolyTime f ∧ ∀ w, IntegerPair (f w) ∧
          (A w ↔ Binary.language r (f w)) := by
  refine ⟨membership r,?_⟩
  intro A h
  obtain ⟨f,time,ok⟩ := reduction A h
  exact ⟨f,time,fun w => ⟨(ok w).1,(ok w).2 r⟩⟩

end
end Bridge.Integral
