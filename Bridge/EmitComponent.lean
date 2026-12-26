import Bridge.EmitFlux

namespace Bridge.Forward.Fan
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open SectionI SectionI.TheoremT SectionI.Fib.CT SectionI.Fib.Hol SectionI.H1Cert
open SingleCut Chain Chain.Cuts ColumnFaces
open Chain.Patch (dart)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 550000
variable {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q L H C A k f : Nat} {mask : List Bool}
    (s : Scene I reg p q H C A k f mask)

variable (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (a : SingleCut.Column.Seats (Sum (Fin n) Bool))
    (j : SingleCut.Column.Switches (Slots.Item I.problem.cnf))

abbrev rows := RowOwnership.table (frameOf reg) (ExteriorRoute.outside reg.join) I rfl
abbrev component (c : Nat) := branch reg (rows reg) (fun _ => false) (hinges I reg a j) c

theorem component_mem (c v : Nat) :
    v ∈ component reg a j c ↔ Here I.problem v ∧ Reach (forest reg (hinges I reg a j)) v c :=
  branch_mem reg _ _ _ _ _

theorem distinct_sides {w c : Nat} (hw : w < 2) (hc : c < 2)
    (path : Reach (forest reg (hinges I reg a j)) w c) : w=c := by
  have refl : w=0 ∨ w=1 := by omega
  have next : c=0 ∨ c=1 := by omega
  rcases refl with rfl|rfl <;> rcases next with rfl|rfl <;> try rfl
  · have sep := RowOwnership.physical (frameOf reg) (ExteriorRoute.outside reg.join)
      I rfl a j .left .right
    rw [Sequence.left,Sequence.right] at sep
    exact Bool.noConfusion (sep.mp path)
  · have sep := RowOwnership.physical (frameOf reg) (ExteriorRoute.outside reg.join)
      I rfl a j .right .left
    rw [Sequence.right,Sequence.left] at sep
    exact Bool.noConfusion (sep.mp path)

variable {reg a j}
    (z : Scene I reg p q H C A k f (hinges I reg a j))
    {c v w : Nat}

theorem inside_cut (fine : Precision I.problem p q L)
    (hv : Here I.problem v) (hw : w ∈ list z v)
    (missing : ¬reg.full.kept (hinges I reg a j) v w) :
    forest reg (hinges I reg a j) v w := by
  obtain ⟨ne,x,hx,y,hy,diff,b,d,_⟩ := Cuts.link fine hv hw
  obtain ⟨xv,xw⟩ := endpoints b
  obtain ⟨yw,yv⟩ := endpoints d
  exact ⟨⟨ne,x,y,(face_iff _ _).mp hx,(face_iff _ _).mp hy,diff,xv,xw,yv,yw⟩,missing⟩

theorem inside_hinge (fine : Precision I.problem p q L)
    (hc : c < 2) (mem : v ∈ component reg a j c) (side : w ∈ list z v)
    (out : w ∉ component reg a j c) (ne : w ≠ c) :
    reg.full.kept (hinges I reg a j) v w := by
  obtain ⟨hv,path⟩ := (component_mem reg a j _ _).mp mem
  apply Classical.byContradiction
  intro off
  have edge := inside_cut z fine hv side off
  have walk : Reach (forest reg (hinges I reg a j)) w c :=
    .step ⟨Dual.ie_symm edge.1,fun h => off (reg.full.sym _ _ _ h)⟩ path
  by_cases low : 3 ≤ w
  · have lim := (Dual.ie_lt (Column.built (Sequence.flags I.problem)).1.invariant.1 edge.1).2
    rw [Column.size] at lim
    exact out ((component_mem reg a j _ _).mpr
      ⟨here_iff.mpr ⟨low,by have := Sequence.flags_count I.problem; omega⟩,walk⟩)
  by_cases small : w < 2
  · exact ne (distinct_sides reg a j small hc walk)
  have e : w = 2 := by omega
  subst w
  have three := Column.third_only _ (Dual.ie_symm edge.1)
  subst v
  exact off (reg.full.sym _ _ _ (RowOwnership.top (frameOf reg) (ExteriorRoute.outside reg.join)
    I rfl a j))

theorem outside_hinge (fine : Precision I.problem p q L)
    (hc : c < 3) (rad : v ∈ FanPath.source (Sequence.flags I.problem) c)
    (out : v ∉ component reg a j c) :
    vector z (lookup z c v) c = vector z (lookup z v c) c := by
  have hv := FanPath.subset I.problem hc rad
  have hw : c ∈ list z v := (FanPath.matches_source fine hc hv).mp rad
  have kept : reg.full.kept (hinges I reg a j) v c := by
    apply Classical.byContradiction
    intro off
    exact out ((component_mem reg a j _ _).mpr ⟨hv,.single (inside_cut z fine hv hw off)⟩)
  exact (hinge z fine hv hw kept).2.symm

end
end Bridge.Forward.Fan
