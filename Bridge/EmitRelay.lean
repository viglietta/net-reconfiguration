import Bridge.EmitSelector
import ConvexUnfolding.Nets.Canonical.ContactAxes

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open SectionI SectionI.Ext SectionI.TheoremT SectionI.Fib.CT SectionI.Fib.Hol
open SectionJ.TheoremT SectionJ.TheoremT.SourcePhase SectionJ.Registered
open SingleCut Chain Chain.Cuts ColumnFaces
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 560000
variable {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q L H C A k f : Nat} {mask : List Bool}
open Fan
variable {a : SingleCut.Column.Seats (Sum (Fin n) Bool)}
    {j : SingleCut.Column.Switches (Slots.Item I.problem.cnf)}
    (z : Scene I reg p q H C A k f (hinges I reg a j))
open SectionC.CircuitBounds SectionI.PropW SectionJ.Canonical
open RationalTreeDevelopment SectionI.Fib.FwdK

private def pairSides (c : ContactCode) :=
  !CanB.bList.contains c.2.1 && CanB.bList.contains c.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem side_check : CanB.candFlat.all pairSides = true := by decide +kernel

theorem sides (c : ContactCode) (hc : c ∈ CanB.candFlat) :
    CanB.bList.contains c.2.1 = false ∧ CanB.bList.contains c.1 = true := by
  have h := List.all_eq_true.mp side_check c hc
  simpa only [pairSides,Bool.and_eq_true,Bool.not_eq_true'] using h

theorem canon_point (i l : Nat) (hl : l < 3) :
    corner (ideal i) (slot l) = canonicalPoint i l := by
  have read (s : Triangle Rat) (j : Fin 3) :
      corner s j = (corners3 s).getD j.val (0,0) := by
    rcases fin3_cases j with rfl|rfl|rfl <;> rfl
  rw [read,ideal_corners]
  change (CanB.triL i).getD (l%3) (0,0) = _
  rw [Nat.mod_eq_of_lt hl]
  rfl

theorem registered_row (c : ContactCode) (hc : c ∈ CanB.candFlat) (nz : c.2.2.1 ≠ 0)
    (r : RowCode) (hr : r ∈ c.2.2.2) :
    contactRow c r ∈ contactRows (classifyPair (CanB.triL c.2.1) (CanB.triL c.1)) := by
  rw [CanB.candCheck1_spec _ CanB.cand_ok c hc,CanB.expectC,ite_eq_right nz]
  split <;> exact List.mem_map.mpr ⟨r,hr,rfl⟩

theorem canonical_box (i : Nat) (hi : i < 1797) (x : Q2) (hx : x ∈ CanB.triL i) : Box x 8 := by
  rw [← actual_triangles] at hx
  exact layoutTri_box _ _ _ canonical_footprint i hi x hx

theorem row_info (c : ContactCode) (hc : c ∈ CanB.candFlat) (nz : c.2.2.1 ≠ 0)
    (r : RowCode) (hr : r ∈ c.2.2.2) :
    canonicalPoint c.2.1 r.1 = canonicalPoint c.1 r.2.1 ∧ Box (contactRow c r).2.2 16 := by
  obtain ⟨ha,hb⟩ := contact_face_bounds c hc
  have b := classify_row_bounds _ _ 8 (by decide)
    (canonical_box _ hb) (canonical_box _ ha) _ (registered_row c hc nz r hr)
  rw [show (2:Rat)*8 = 16 by decide +kernel] at b
  exact b.2.2

private theorem turn (e x a b : Q2) (m : Rat × Q2) (δ : Rat) :
    det2 e (sub2 b a) =
      det2 e (sub2 (sub2 b (phaseAt (twist m δ true) x))
        (sub2 a (phaseAt (twist m δ false) x))) + δ * dot2 e (sub2 x centerPoint) := by
  simp only [det2,dot2,twist,ite_true,Bool.false_eq_true,ite_false,phaseAt,add2,sub2,J2,scale2]
  grind only

theorem value_decompose (U : Nat → Fin 3 → Q2) (m : Rat × Q2) (δ : Rat)
    (c : ContactCode) (hc : c ∈ CanB.candFlat) (nz : c.2.2.1 ≠ 0) (r : RowCode)
    (hr : r ∈ c.2.2.2) :
    value U c.2.1 c.1 (contactRow c r) =
      value (clean U m δ) c.2.1 c.1 (contactRow c r) + δ * Shift.delta c r := by
  obtain ⟨g,b⟩ := sides c hc
  obtain ⟨x,y,_⟩ := contact_row_bounds c hc r hr
  have rx : (contactRow c r).1 = r.1 := rfl
  have ry : (contactRow c r).2.1 = r.2.1 := rfl
  unfold value clean
  rw [rx,ry,g,b,canon_point _ _ x,canon_point _ _ y,(row_info c hc nz r hr).1]
  exact turn _ _ _ _ _ _

end
end Bridge.Forward
