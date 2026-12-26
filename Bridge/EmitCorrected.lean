import Bridge.EmitPacket

namespace Bridge.Emit.Physical
open Complexity SingleCut ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open SectionC.DyadicBounds SectionC.SourcePlacement SectionC.SourceReferenceGradients
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList dropWord dropWord_polyTime dropWord_spec)
open SectionI.Reg (ratWord mapWith_spec)
open RationalArea (Q3)
open Padded (Point)
open Chain.Patch (point mark window)

variable {ι : Type} (d : Problem ι) (p q : Nat) (t : Rat)

private theorem shift (i : Nat) (xs : List Sample) (a : Sample) (ys : List Sample)
    (e : xs.drop i = a::ys) :
    ∃ u, ((0,0)::xs).drop i = u::a::ys := by
  cases i with
  | zero => exact ⟨(0,0),by simpa using e⟩
  | succ i =>
    rw [List.drop_succ_cons]
    rw [show i+1=i+1 by rfl,← List.drop_drop] at e
    cases h : xs.drop i with
    | nil => rw [h] at e; contradiction
    | cons u us =>
      rw [h,List.drop_succ_cons,List.drop_zero] at e
      exact ⟨u,by rw [e]⟩

noncomputable def shifted (v : Point d) :=
  ((0,0)::Chain.Patch.line d p q).drop (Chain.index d v)

variable {p q} {b : Nat} (fine : Chain.Precision d p q b)
include fine

private theorem plain (v : Point d) (hv : v ∈ Chain.column d) :
    packet (ratWord t) (samples (shifted d p q v)) [] = points [Correct.point d p q t v] := by
  obtain ⟨a,x,cs,e,_⟩ := Chain.Patch.read d fine v hv
  obtain ⟨u,s⟩ := shift _ _ _ _ e
  rw [shifted,s,packet_plain,Correct.on_column _ _ _ _ v hv,Correct.spine,e]
  rfl

private theorem extra (l : ι × Bool) :
    packet (ratWord t) (samples (shifted d p q (.Q l))) (points [point d p q (.Y l)]) =
      points [Correct.point d p q t (.Q l), Correct.point d p q t (.Y l)] := by
  obtain ⟨a,x,z,b,cs,ex,ez,_⟩ := Chain.Patch.group d fine l
  rw [shifted,Chain.consecutive,List.drop_succ_cons]
  change packet _ (samples (window d p q (.P l))) _ = _
  rw [ex,packet_extra]
  change _ = points [Correct.spine d p q t (.Q l), (Correct.apex d p q t l).tip]
  simp only [Correct.apex,Correct.spine,Chain.Patch.source,ex,ez]
  rfl

theorem packet_spec (v : Point d) (hv : v ∈ Chain.column d) :
    packet (ratWord t) (samples (shifted d p q v))
      (secondWord (points ((Chain.Patch.emit d v).map (point d p q)))) =
    points ((Chain.Patch.emit d v).map (Correct.point d p q t)) := by
  have e (y : Q3) (ys : List Q3) : secondWord (points (y::ys)) = points ys :=
    secondWord_pair _ _
  cases v with
  | Q l => simp only [Chain.Patch.emit,List.map_cons,List.map_nil,e]; exact extra d t fine l
  | _ => simp only [Chain.Patch.emit,List.map_cons,List.map_nil,e]; exact plain d t fine _ hv

end Bridge.Emit.Physical
