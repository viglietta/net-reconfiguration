import Bridge.ChainGlue
import ConvexUnfolding.Nets.Fibers.FootprintG4

namespace Bridge.Chain.Cuts
open ConvexUnfolding TriangleSemantics PlaneRigidity MaskAdapter
open ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionC SourcePlacement
open ConvexUnfolding.RationalArea (Q3)
open SingleCut
open RootCut

noncomputable section
variable {ι : Type} (d : Problem ι) (p q : Nat)

def fixed (v : Nat) := RegisteredPatch.fixed (Sequence.flags d) id v

def footprint (H : Nat → Rat) (i : Nat) : Q3 :=
  let j := i - Padded.count d
  ⟨(G4.pt j).1,(G4.pt j).2,H j⟩

def chart (H : Nat → Rat) (t : Table) := {t with outside := footprint d H}

theorem fixed_value (v : Nat) : fixed d v = if v < 3 then v else v+Padded.count d := by
  rw [fixed,RegisteredPatch.fixed,ColumnFaces.number,Sequence.flags_count]
  rfl

theorem fixed_projection (t : Table) (H : Nat → Rat) (v : Nat) :
    Holonomy.pos (pt d p q (chart d H t)) (fixed d v) = G4.pt v := by
  have h := G4.g4_ok
  unfold G4.g4ok at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨l,r⟩,c⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := h
  rw [fixed_value,Holonomy.pos,pt,Patch.positions]
  by_cases hv : v < 3
  · rw [ite_eq_left hv,ite_eq_left (by omega : v < 3 + Padded.count d)]
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hv' with rfl|rfl|rfl
    · rw [Patch.left,l]; rfl
    · rw [Patch.right,r]; rfl
    · rw [c]; rfl
  · rw [ite_eq_right hv,ite_eq_right (by omega : ¬v+Padded.count d < 3+Padded.count d)]
    simp [chart,footprint,Faces.xy]

theorem first_projection (t : Table) :
    Holonomy.pos (pt d p q t) 3 = RootSources.O := by
  classical
  have first : index d .first = 0 := by
    simp [index,column,Sequence.order,List.filter_cons,onColumn]
  rw [← Sequence.first d,Holonomy.pos,pt,Patch.physical]
  change (1/2,(Patch.source d p q .first).1) = _
  rw [Patch.source,Patch.window,first,Patch.line,samples,provisional,column,
    Sequence.order,List.filter_cons,ite_eq_left (show onColumn d .first = true from rfl),
    List.map_cons,grid,draw]
  rfl

private def bounded (c : Nat) := (G4.candidates c).all fun y =>
  decide (sq (sub (G4.pt y) (G4.pt c)) < 32)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem checked : bounded 0 ∧ bounded 1 ∧ bounded 2 := by decide +kernel

theorem bounds {c y : Nat} (hc : c = 0 ∨ c = 1 ∨ c = 2) (hy : y ∈ G4.candidates c) :
    let e := sub (G4.pt y) (G4.pt c)
    G4.mu c < dot e (sub RootSources.O (G4.pt c)) ∧ sq e ≠ 0 ∧ sq e < 32 := by
  intro e
  have hd : G4.mu c < dot e (sub RootSources.O (G4.pt c)) := (G4.g4_spec c hc y hy).1
  have pos : 0 < G4.mu c := by unfold G4.mu; split <;> decide +kernel
  have good : bounded c := by
    rcases hc with rfl|rfl|rfl
    · exact checked.1
    · exact checked.2.1
    · exact checked.2.2
  refine ⟨hd,?_,of_decide_eq_true (List.all_eq_true.mp good _ hy)⟩
  intro bad
  rw [(sq_zero_iff e).mp bad] at hd
  simp [dot,zero] at hd
  grind only

theorem projection (D : BinaryTarget.Data) (M : Mesh) (mask : List Bool)
    (t : Table) (H : Nat → Rat) (S : List Nat) {c y : Nat}
    (hc : c = 0 ∨ c = 1 ∨ c = 2) (hy : y ∈ G4.candidates c) :
    let g := sample d D M mask p q (chart d H t) S c (fixed d y)
    G4.mu c < RootSources.dist g ∧ g.proj 3 = RootSources.dist g ∧
      sq g.axis ≠ 0 ∧ sq g.axis < 32 := by
  intro g
  have hc' : fixed d c = c := by rw [fixed_value,ite_eq_left (by omega : c < 3)]
  have a : g.pos c = G4.pt c := by
    have e := fixed_projection d p q t H c
    rw [hc'] at e
    exact e
  have b : g.pos (fixed d y) = G4.pt y := fixed_projection d p q t H y
  have u : g.pos 3 = RootSources.O := first_projection d p q _
  have e : g.axis = sub (G4.pt y) (G4.pt c) := by
    change sub (g.pos (fixed d y)) (g.pos c) = _
    rw [a,b]
  have j : g.proj 3 = RootSources.dist g := by rw [Sample.proj,u]; rfl
  refine ⟨?_,j,?_⟩
  · change G4.mu c < dot g.axis (sub RootSources.O (g.pos c))
    rw [a,e]
    exact (bounds hc hy).1
  · rw [e]
    exact (bounds hc hy).2

end
end Bridge.Chain.Cuts
