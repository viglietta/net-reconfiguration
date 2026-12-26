module

public import ConvexUnfolding.Nets.Tables.H1TemplateGeometry
public import ConvexUnfolding.Nets.Guards.H1Guard
public import ConvexUnfolding.Nets.Fibers.CutHolonomy

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Literal oriented template incidences and the retained boundary of each fired
edge subtree. This instantiates cancellation in the cut-holonomy theorem
before any source or exterior decoding.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionI.H1Cert.Dual
open ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.TriangleSemantics

def h1Directed (f : Nat × Nat × Nat) (a b : Nat) : Bool :=
  (f.1 == a && f.2.1 == b) || (f.2.1 == a && f.2.2 == b) || (f.2.2 == a && f.1 == b)

def h1LeftFace (a b : Nat) : Nat := templateFaces.findIdx (fun f => h1Directed f a b)

def h1Neighbours (z : Nat) : List Nat := (h1Star z).map (fun f => (h1SpokePair z f).1)

def h1HasLabel (f : Nat × Nat × Nat) (z : Nat) : Bool :=
  z == f.1 || z == f.2.1 || z == f.2.2

def h1IncidenceCheck (z w : Nat) : Bool :=
  let i := h1LeftFace z w
  let j := h1LeftFace w z
  let f := templateFaces.getD i (0,0,0)
  let g := templateFaces.getD j (0,0,0)
  decide (z ≠ w) && decide (i < templateFaces.length) && decide (j < templateFaces.length) &&
    decide (f ≠ g) && h1HasLabel f z && h1HasLabel f w && h1HasLabel g z && h1HasLabel g w

def h1NeighbourCheck (z : Nat) : Bool :=
  let nb := h1Neighbours z
  decide nb.Nodup && (adj z).all (fun w => nb.contains w) &&
    (nb.zip (Hol.rot1 nb)).all (fun p => h1LeftFace p.2 z == h1LeftFace z p.1) &&
    nb.all (fun w =>
      decide (w < 71) && (decide (w < 3) || (h1Neighbours w).contains z) && h1IncidenceCheck z w)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem h1NeighbourChecks : (List.range' 3 68).all h1NeighbourCheck = true := by decide +kernel

private theorem h1_has_label (t : Nat × Nat × Nat) (z : Nat) (h : h1HasLabel t z=true) : mem3 t z := by
  unfold h1HasLabel at h
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  unfold mem3
  grind only

private theorem h1_face_mem {i : Nat} (h : i<templateFaces.length) :
    templateFaces.getD i (0,0,0) ∈ templateFaces := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem h

theorem h1_guard_neighbours (z : Nat) (hz : IsHelper z) :
    (h1Neighbours z).Nodup ∧ (∀ w ∈ adj z, w ∈ h1Neighbours z) ∧
    Hol.Cyclic h1LeftFace z (h1Neighbours z) ∧
    ∀ w ∈ h1Neighbours z, w < 71 ∧ (IsHelper w → z ∈ h1Neighbours w) ∧
      IntEdge mem3 (· ∈ templateFaces) z w := by
  have hc := List.all_eq_true.mp h1NeighbourChecks z (List.mem_range'_1.mpr ⟨hz.1,hz.2⟩)
  simp only [h1NeighbourCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    beq_iff_eq,List.contains_iff_mem] at hc
  refine ⟨hc.1.1.1,hc.1.1.2,hc.1.2,?_⟩
  intro w hw
  obtain ⟨⟨hw71,hs⟩,hi⟩ := hc.2 w hw
  refine ⟨hw71,?_,?_⟩
  · intro hw'
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at hs
    exact hs.resolve_left (by have := hw'.1; omega)
  · simp only [h1IncidenceCheck,Bool.and_eq_true,decide_eq_true_eq] at hi
    obtain ⟨⟨⟨⟨⟨⟨⟨hzw,hf⟩,hg⟩,hne⟩,hfz⟩,hfw⟩,hgz⟩,hgw⟩ := hi
    exact ⟨hzw,_,_,h1_face_mem hf,h1_face_mem hg,hne,h1_has_label _ _ hfz,
      h1_has_label _ _ hfw,h1_has_label _ _ hgz,h1_has_label _ _ hgw⟩

open Classical in
noncomputable def h1Subtree (par : Nat → Nat) (x : Nat) : List Nat :=
  (List.range' 3 68).filter (fun z => decide (z=x ∨ Anc par x z))

theorem h1_subtree_mem (par : Nat → Nat) (x z : Nat) :
    z ∈ h1Subtree par x ↔ IsHelper z ∧ (z=x ∨ Anc par x z) := by
  simp only [h1Subtree,List.mem_filter,List.mem_range'_1,decide_eq_true_eq,IsHelper]

theorem h1_subtree_boundary (N : Nat) (mask : List Bool) (j : Nat) (hj : j<13)
    (par : Nat → Nat) (hc : GuardCut N mask j par) (x z w : Nat)
    (hz : z ∈ h1Subtree par x) (hw : w ∈ h1Neighbours z) (hwout : w ∉ h1Subtree par x)
    (hne : ¬ (z=x ∧ w=par x)) : KeptM N mask (guardLabel N j z) (guardLabel N j w) := by
  classical
  obtain ⟨hz',hzs⟩ := (h1_subtree_mem par x z).mp hz
  obtain ⟨hw71,_,hie⟩ := (h1_guard_neighbours z hz').2.2.2 w hw
  have hi := (transfer_ie template_good (guard_relabel N j hj) hz'.2 hw71).mpr hie
  apply Classical.byContradiction
  intro hcut
  rcases (hc z w hz'.2 hw71).mp ⟨hi,hcut⟩ with ⟨_,hpar⟩ | ⟨hw',hpar⟩
  · rcases hzs with rfl | ha
    · exact hne ⟨rfl,hpar.symm⟩
    · cases ha with
      | step _ hp => exact hwout ((h1_subtree_mem _ _ _).mpr ⟨hpar ▸ hp,Or.inl hpar.symm⟩)
      | up _ hp => exact hwout ((h1_subtree_mem _ _ _).mpr ⟨hpar ▸ (anc_helper hp).2,Or.inr (hpar ▸ hp)⟩)
  · apply hwout
    apply (h1_subtree_mem _ _ _).mpr
    refine ⟨hw',Or.inr ?_⟩
    rw [← hpar] at hzs
    rcases hzs with h | h
    · subst x
      exact Anc.step hw' (hpar.symm ▸ hz')
    · exact Anc.up hw' h

theorem h1_subtree_holonomy (N : Nat) (mask : List Bool) (j : Nat) (hj : j<13)
    (par : Nat → Nat) (hp : IsRimForest par) (hc : GuardCut N mask j par)
    (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat)
    (hglue : ∀ z, IsHelper z → ∀ w ∈ h1Neighbours z,
      KeptM N mask (guardLabel N j z) (guardLabel N j w) →
      u (h1LeftFace z w) z = u (h1LeftFace w z) z ∧ u (h1LeftFace z w) w = u (h1LeftFace w z) w)
    (hcompat : ∀ z, IsHelper z → ∀ w ∈ h1Neighbours z, IsHelper w → Hol.EdgeCompat pos u h1LeftFace z w)
    (x : Nat) (hx : IsHelper x) (e p : Point Rat) :
    Hol.Phi pos u h1LeftFace e p x (par x) =
      -Hol.qS pos u h1LeftFace h1Neighbours (h1Subtree par x) e p := by
  classical
  let S := h1Subtree par x
  have hnod : S.Nodup := (show (List.range' 3 68).Nodup by decide).filter _
  have hmem (z : Nat) (hz : z∈S) := ((h1_subtree_mem par x z).mp hz).1
  have hout : par x ∉ S := by
    intro h
    obtain ⟨ht,hht⟩ := hp.2
    rcases ((h1_subtree_mem par x _).mp h).2 with he|ha
    · have hh := hht x hx
      rw [he] at hh
      exact Nat.lt_irrefl _ hh
    · have := anc_ht hht ha
      have := hht x hx
      omega
  apply Hol.cut_holonomy pos u h1LeftFace S hnod h1Neighbours
    (fun z hz => (h1_guard_neighbours z (hmem z hz)).1)
    (fun z hz => (h1_guard_neighbours z (hmem z hz)).2.2.1)
    (fun z hz w hw hn => ((h1_guard_neighbours z (hmem z hz)).2.2.2 w hn).2.1 (hmem w hw))
    x (par x) ((h1_subtree_mem _ _ _).mpr ⟨hx,Or.inl rfl⟩) hout
    ((h1_guard_neighbours x hx).2.1 _ (hp.1 x hx))
  · intro z hz w hw hwout hne
    exact hglue z (hmem z hz) w hw (h1_subtree_boundary N mask j hj par hc x z w hz hw hwout hne)
  · intro z hz w hw hn
    exact hcompat z (hmem z hz) w hw (hmem w hn)

end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_subtree_holonomy
