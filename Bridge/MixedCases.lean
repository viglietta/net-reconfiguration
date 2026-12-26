import Bridge.MixedBoundary
import Bridge.MixedGap
import ConvexUnfolding.Nets.Tables.RootMassFaces

namespace Bridge.Forward.Mixed
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Ext SectionI.TheoremT SectionI.PropW
open SectionC.DyadicBounds SectionC.SourcePlacement SectionK.ExteriorGrid SectionK.MixedFaces
open SectionH.CountingExterior.ExteriorMesh SectionJ.Registered SectionJ.TheoremT.SourcePhase
open SingleCut Chain.Cuts
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 16000

open ColumnFaces
abbrev onFace := Bridge.Column.corner

def Across (c : Nat) (u : Face) : Prop :=
  ∀ v, onFace u v → v < 3 → v = c

def Upper (c j : Nat) : Prop :=
  (c = 0 ∧ (j = 137 ∨ j = 286)) ∨ (c = 1 ∧ (j = 143 ∨ j = 281))

def Lower (c j : Nat) : Prop :=
  (c = 0 ∧ (j ≤ 7 ∨ j = 140)) ∨ (c = 1 ∧ (j = 140 ∨ (144 ≤ j ∧ j ≤ 151)))

def Leaf (c j : Nat) : Prop := (c = 0 ∧ j = 139) ∨ (c = 1 ∧ j = 141)

private def census (j : Nat) : Bool :=
  (!commonRoot (shape 2) (tabLabels j) || [0,1,2,3,4,5,6,7,137,139,140,286].contains j) &&
  (!commonRoot (shape 3) (tabLabels j) || [140,141,143,144,145,146,147,148,149,150,151,281].contains j)

private theorem table : (List.range 561).all census = true := by decide +kernel

theorem upper_index {a j : Nat} (hj : j < 1797) (share : commonRoot (shape a) (F0 j) = true) :
    j < 561 := by
  by_cases h : j < 561
  · exact h
  have b := SectionK.RootMass.lower_face_labels j (by omega) hj
  simp only [SectionK.RootMass.lowerFaceCheck,SectionK.RootMass.lowerPoint,
    Bool.and_eq_true,decide_eq_true_eq] at b
  obtain ⟨r,s,le,e⟩ := common_root_indices _ _ share
  rw [e] at le
  rcases fin3_cases s with rfl|rfl|rfl
  · change (F0 j).1 < 3 at le; omega
  · change (F0 j).2.1 < 3 at le; omega
  · change (F0 j).2.2 < 3 at le; omega

theorem strip_rows {c j : Nat} (hc : c < 2) (hj : j < 1797)
    (shared : commonRoot (shape (2+c)) (F0 j) = true) :
    Upper c j ∨ Lower c j ∨ Leaf c j := by
  have x := List.all_eq_true.mp table j (List.mem_range.mpr (upper_index hj shared))
  simp only [census,show tabLabels j = F0 j from lkF j,Bool.and_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',List.contains_iff_mem,List.mem_cons,List.not_mem_nil] at x
  rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl
  · change commonRoot (shape 2) (F0 j) = true at shared
    have := x.1.resolve_left (by rw [shared]; decide)
    simp at this
    unfold Upper Lower Leaf
    omega
  · change commonRoot (shape 3) (F0 j) = true at shared
    have := x.2.resolve_left (by rw [shared]; decide)
    simp at this
    unfold Upper Lower Leaf
    omega

theorem cap_rows {a j : Nat} (ha : a = 0 ∨ a = 1 ∨ a = 4) (hj : j < 1797)
    (shared : commonRoot (shape a) (F0 j) = true) :
    protectedPair a j ∨ (a < 2 ∧ Lower a j) ∨ (a = 4 ∧ ∃ c, Upper c j) := by
  have h := fixed_boundary_coverage a j ha (upper_index hj shared) (by
    rw [show tabLabels j = F0 j from lkF j]; exact shared)
  rcases h with e|e|e
  · exact .inl (.inl e)
  · exact .inl (.inr (.inl e))
  rcases ha with rfl|rfl|rfl
  · simp [boundaryResidual] at e
    unfold protectedPair Lower
    omega
  · simp [boundaryResidual] at e
    unfold protectedPair Lower
    omega
  · simp [boundaryResidual] at e
    refine .inr (.inr ⟨rfl,?_⟩)
    by_cases h : j = 137 ∨ j = 286
    · exact ⟨0,.inl ⟨rfl,h⟩⟩
    · exact ⟨1,.inr ⟨rfl,by omega⟩⟩

private theorem walk {l x : Nat} {u : Face} {fs : List Bool} (m : u ∈ series l x fs)
    (hl : 3 ≤ l) (hx : 3 ≤ x) :
    (∃ t, 3 ≤ t ∧ u = (0,1,t)) ∨ (∃ c, c < 2 ∧ Across c u) := by
  induction fs generalizing l x with
  | nil =>
    exact .inl ⟨l,hl,List.mem_singleton.mp m⟩
  | cons b fs ih =>
    rw [series,List.mem_append] at m
    rcases m with h|h
    · right
      cases b <;> simp only [block,Bool.false_eq_true,ite_false,ite_true,List.mem_cons,
        List.not_mem_nil,or_false] at h
      · rcases h with rfl|rfl
        · exact ⟨1,by decide,by simp only [Across,onFace,Bridge.Column.corner]; intros; omega⟩
        · exact ⟨0,by decide,by simp only [Across,onFace,Bridge.Column.corner]; intros; omega⟩
      · rcases h with rfl|rfl|rfl|rfl
        · exact ⟨1,by decide,by simp only [Across,onFace,Bridge.Column.corner]; intros; omega⟩
        all_goals exact ⟨0,by decide,by simp only [Across,onFace,Bridge.Column.corner]; intros; omega⟩
    · exact ih h hx (by split <;> omega)

theorem shape_cases {fs : List Bool} {u : Face} (m : u ∈ faces fs) :
    (∃ a, (a = 0 ∨ a = 1 ∨ a = 4) ∧ u = cap fs a ∧ Like a u) ∨
    (∃ c, c < 2 ∧ Across c u) := by
  simp only [faces,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with (rfl|rfl)|h
  · left
    refine ⟨1,by decide,rfl,fun v hv => ?_⟩
    rcases hv with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · left
    refine ⟨0,by decide,rfl,fun v hv => ?_⟩
    rcases hv with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  rcases walk h (by decide) (by decide) with ⟨t,ht,rfl⟩|e
  · left
    have l : (0,1,t) ∈ faces fs := List.mem_append_right _ h
    have same := (Chain.Patch.coherent fs).uniq _ _ ((face_iff _ _).mp l)
      ((face_iff _ _).mp (last fs)) 0 1 (.inl ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩)
    refine ⟨4,by decide,same,fun v hv => ?_⟩
    rcases hv with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,centre ht⟩
  · exact .inr e

theorem strip_like {u : Face} {c : Nat} (hc : c < 2) (h : Across c u) : Like (2+c) u := by
  intro v m
  by_cases e : v < 3
  · have := h v m e
    subst v
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩
  · rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> exact ⟨2,centre (by omega)⟩

end
end Bridge.Forward.Mixed
