import Bridge.EmitComponent
import Bridge.ChainFanFaces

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

abbrev atSide (x y : Nat) := vector s (lookup s x y)

def spread (I : Instance n) (p q c : Nat) (E : Point Rat) (v : Nat) :=
  charge I.problem p q v * dot E
    (sub (position I.problem p q c) (position I.problem p q v))

variable {a : SingleCut.Column.Seats (Sum (Fin n) Bool)}
    {j : SingleCut.Column.Switches (Slots.Item I.problem.cnf)}
    (z : Scene I reg p q H C A k f (hinges I reg a j))

theorem root_flux (fine : Precision I.problem p q L) {c : Nat} (hc : c < 2)
    (E : Point Rat) :
    det E (sub (atSide z c (FanPath.start c) c) (atSide z (FanPath.finish c) c c)) =
      lsum (component reg a j c) (spread I p q c E) := by
  have hc' : c < 3 := by omega
  let R := FanPath.source (Sequence.flags I.problem) c
  let S := component reg a j c
  have simple : S.Nodup := branch_simple reg _ _ _ _
  have on (v : Nat) (hv : v ∈ S) : Here I.problem v := ((component_mem reg a j c v).mp hv).1
  have out : c ∉ S := by
    intro mem
    have := (here_iff.mp (on c mem)).1
    omega
  have field : Local I.problem D M (hinges I reg a j) p q (data z) := z.frame.strain _ _
  have sum := flux (point z) (vector z) (lookup z) (list z) S R c simple
    (FanPath.source_simple _ _).1 out
    (fun v hv => ⟨(physical z fine (on v hv)).1,(physical z fine (on v hv)).2.1⟩)
    (fun v hv w hw adj => reciprocal fine (on v hv) (on w hw) adj)
    (fun v hv => FanPath.matches_source fine hc' (on v hv))
    (fun v hv _ adj => compatible reg z.route fine field (on v hv) adj)
    (fun v hv _ adj off ne => hinge z fine (on v hv) adj (inside_hinge z fine hc hv adj off ne))
    (fun _ hz he => outside_hinge z fine hc' hz he) E
  have via : FanPath.via (fun i l => lookup z l c = lookup z c i)
      (FanPath.start c) R (FanPath.finish c) :=
    FanPath.through (Sequence.flags I.problem) (addr D M (hinges I reg a j))
      (data z).fallback hc'
  rw [fan_sum _ _ _ _ _ via] at sum
  refine sum.trans ?_
  obtain ⟨x,hx,edge⟩ := FanPath.patch_port (Sequence.flags I.problem) hc'
  apply lsum_congr
  intro v hv
  obtain ⟨vel,place⟩ := (physical z fine (on v hv)).2.2
  rw [vel,place,restore z hx (endpoints edge).1]
  rfl

theorem top_meet (fine : Precision I.problem p q L) : atSide z 2 0 2 = atSide z 1 2 2 := by
  have hv : Here I.problem 3 := ⟨.first,List.mem_cons_self,Sequence.first I.problem⟩
  have hw : 2 ∈ list z 3 := (FanPath.matches_source fine (by decide : 2 < 3) hv).mp
    (show 3 ∈ FanPath.source (Sequence.flags I.problem) 2 from List.mem_cons_self)
  have kept : reg.full.kept (hinges I reg a j) 3 2 :=
    reg.full.sym _ _ _ (RowOwnership.top (frameOf reg) (ExteriorRoute.outside reg.join) I rfl a j)
  have via : lookup z 3 2 = lookup z 2 0 ∧ lookup z 1 2 = lookup z 2 3 :=
    FanPath.through (Sequence.flags I.problem) (addr D M (hinges I reg a j))
      (data z).fallback (by decide : 2 < 3)
  unfold atSide
  rw [← via.1,via.2]
  exact (hinge z fine hv hw kept).2

end
end Bridge.Forward.Fan
