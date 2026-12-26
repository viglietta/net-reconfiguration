import Bridge.EmitRigid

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

private theorem score (S : List Nat) (b : Nat → Rat) (P : Nat → Point Rat)
    (r E : Point Rat) :
    lsum S (fun v => b v * dot E (sub r (P v))) =
      dot E (sub2 (scale2 (lsum S b) r)
        (lsum S (fun v => b v * (P v).1),lsum S (fun v => b v * (P v).2))) := by
  induction S with
  | nil => simp only [lsum,dot,sub2,scale2]; grind only
  | cons v vs ih =>
    simp only [lsum_cons,ih]
    simp only [dot,sub,sub2,scale2]
    grind only

theorem root_jump (fine : Precision I.problem p q L) {c : Nat} (hc : c < 2) :
    sub2 (atSide z c (FanPath.start c) c) (atSide z (FanPath.finish c) c c) =
      J2 (sub2 (scale2 (charged reg a j c p q) (fpPt c)) (firstMoment reg a j c p q)) := by
  have hp : position I.problem p q c = fpPt c := by
    rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
    · rw [position,Chain.Patch.left,vertices.1]; rfl
    · rw [position,Chain.Patch.right,vertices.2.1]; rfl
  have eq (E : Q2) :
      det E (sub (atSide z c (FanPath.start c) c) (atSide z (FanPath.finish c) c c)) =
        dot E (sub2 (scale2 (charged reg a j c p q) (fpPt c)) (firstMoment reg a j c p q)) := by
    rw [root_flux z fine hc E,←hp]
    exact score _ (charge I.problem p q) (position I.problem p q) _ _
  have ex := eq (1,0)
  have ey := eq (0,1)
  unfold dot det sub at ex ey
  apply Prod.ext <;> simp only [sub2,J2] at * <;> grind only

def predicted (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (a : SingleCut.Column.Seats (Sum (Fin n) Bool))
    (j : SingleCut.Column.Switches (Slots.Item I.problem.cnf)) (p q : Nat) :=
  phase (charged reg a j 0 p q) (charged reg a j 1 p q)
    (firstMoment reg a j 0 p q) (firstMoment reg a j 1 p q)

def residue (c v : Nat) :=
  sub2 (atSide z c (FanPath.start c) v) (predicted reg a j p q c (fpPt v))

private theorem same {a b c d : Q2} (h : sub2 a b = sub2 c d) : sub2 a c = sub2 b d := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  apply Prod.ext <;> simp only [sub2] at * <;> grind only

theorem residues (fine : Precision I.problem p q L) :
    residue z 0 0 = residue z 2 0 ∧ residue z 1 1 = residue z 0 1 ∧
      residue z 2 2 = residue z 1 2 := by
  refine ⟨same ((root_jump z fine (c:=0) (by decide)).trans (initial_jump _ _ _ _).symm),
    same ((root_jump z fine (c:=1) (by decide)).trans (terminal_jump _ _ _ _).symm),?_⟩
  change sub2 (atSide z 2 0 2) _ = sub2 (atSide z 1 2 2) _
  rw [Fan.top_meet z fine,predicted,closing_jump]

private theorem strain_sub {x y a b : Q2} {m : Rat × Q2}
    (h : dot (sub x y) (sub a b) = 0) :
    dot (sub x y) (sub (sub2 a (phaseAt m x)) (sub2 b (phaseAt m y))) = 0 := by
  have h' := perpendicular y x m
  simp only [dot,sub,sub2] at *
  grind only

theorem residue_perp (fine : Precision I.problem p q L) (c : Nat) (hc : c < 3) :
    dot (sub (fpPt (FanPath.start c)) (fpPt c))
      (sub (residue z c (FanPath.start c)) (residue z c c)) = 0 := by
  unfold residue predicted phase
  exact strain_sub (Fan.port_orthogonal z fine (canonical reg a j) hc)

theorem common (fine : Precision I.problem p q L) :
    ∃ m, ∀ c, c < 3 → ∀ v, v = c ∨ v = FanPath.start c → residue z c v = phaseAt m (fpPt v) := by
  obtain ⟨h,g,t⟩ := residues z fine
  have x := residue_perp z fine 0 (by decide)
  have y := residue_perp z fine 1 (by decide)
  have w := residue_perp z fine 2 (by decide)
  simp only [show FanPath.start 0 = 1 by rfl,show FanPath.start 1 = 2 by rfl,
    show FanPath.start 2 = 0 by rfl,←h,←g,←t] at x y w
  obtain ⟨m,u,v,e⟩ := three_rigid _ _ _ x y w
  refine ⟨m,?_⟩
  intro c hc r hr
  rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl <;>
    rcases hr with rfl|rfl
  · exact u.symm
  · exact g.symm.trans v.symm
  · exact v.symm
  · exact t.symm.trans e.symm
  · exact e.symm
  · exact h.symm.trans u.symm

end
end Bridge.Forward
