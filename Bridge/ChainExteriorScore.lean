import Bridge.ChainAtCut
import ConvexUnfolding.Nets.Fibers.ScoreBase

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity
open SectionI SectionI.Fib SectionI.ReliefSelection SectionC.DyadicBounds
open SectionC.SourceRounding SingleCut RootCut RootSources

noncomputable section
variable {ι : Type} {d : Problem ι} {j c y : Nat}

def allowance (d : Problem ι) (c : Nat) := baselineLoad c * Padded.T d + Padded.h d

def baseRise (c j T : Nat) := floorSqrt (baselineFactor c * desired c j) (baselinePrecision T)
def baseCharge (c j T : Nat) := baseRise c j T * baseRise c j T / baselineFactor c

theorem adjusted (hj : 1 ≤ j) (split : Padded.T d = (64*Padded.h d+1)*j) (c : Nat) :
    nu * (baselineLoad c:Rat) + eta j = (allowance d c:Rat)*unit d + unit d/64 := by
  rw [Baseline.shifted hj split]
  have value : unit d*(Padded.T d:Rat) = nu := unit_T d
  have change : nu / (Padded.T d:Rat) = unit d := rfl
  have rate : eta (Padded.T d) = unit d / 64 := by unfold eta; rw [← change]; grind
  rw [change,rate,allowance,Rat.natCast_add,Rat.natCast_mul]
  grind only

theorem baseline_part (hj : 1 ≤ j) (split : Padded.T d = (64*Padded.h d+1)*j)
    (hc : c = 0 ∨ c = 1 ∨ c = 2) (e : Point Rat)
    (pos : 0 < dot e (sub RootSources.O (G4.pt c))) :
    baseCharge c j (Padded.T d) * dot e (sub (G4.pt c) (G4.pt (L43.baseOf c))) ≤
      ((allowance d c:Rat)*unit d + unit d/64) * dot e (sub RootSources.O (G4.pt c)) := by
  have sq : baseRise c j (Padded.T d) * baseRise c j (Padded.T d) ≤ baselineFactor c * desired c j :=
    (floorSqrt_bounds _ _ (Rat.mul_nonneg (Rat.le_of_lt (SBase.baselineFactor_pos c))
      (SBase.desired_nonneg c j))).2.1
  rw [← adjusted hj split c]
  exact SBase.base_term c hc j _ sq _ rfl e pos

private theorem one_term {xs : List Nat} (nd : xs.Nodup) (f : Nat → Rat)
    (b : Nat) (C : Rat) (nonneg : 0 ≤ C) (atBase : b ∈ xs → f b ≤ C)
    (other : ∀ v ∈ xs, v ≠ b → f v ≤ 0) : (xs.map f).sum ≤ C := by
  have sub (ys : List Nat) (bound : ∀ v ∈ ys, f v ≤ 0) : (ys.map f).sum ≤ 0 := by
    induction ys with
    | nil => exact Rat.le_refl
    | cons v vs ih =>
      have a := bound v List.mem_cons_self
      have e := ih (fun w h => bound w (List.mem_cons_of_mem v h))
      rw [List.map_cons,List.sum_cons]
      grind only
  induction xs with
  | nil => exact nonneg
  | cons v vs ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons]
    by_cases h : v = b
    · subst v
      have first := atBase List.mem_cons_self
      have rest := sub vs (fun w hw => other w (List.mem_cons_of_mem _ hw)
        (fun eq => fresh (eq ▸ hw)))
      grind only
    · have first := other v List.mem_cons_self h
      have rest := ih nodup (fun hit => atBase (List.mem_cons_of_mem _ hit))
        (fun w hw => other w (List.mem_cons_of_mem _ hw))
      grind only

def Helper (d : Problem ι) (c z : Nat) : Prop :=
  ∃ i, i < 68 ∧ fixed d ((G4.guardOf c).vertexStart + i) = z

structure Charges (d : Problem ι) (j c : Nat) (outer : List Nat) (κ : Nat → Rat) : Prop where
  shape : ∀ v ∈ outer, v = c ∨ v = fixed d (L43.baseOf c) ∨ Helper d c v
  helper : ∀ v ∈ outer, Helper d c v → 0 ≤ κ v
  base : fixed d (L43.baseOf c) ∈ outer →
    κ (fixed d (L43.baseOf c)) = baseCharge c j (Padded.T d)

theorem outside_part (hj : 1 ≤ j) (split : Padded.T d = (64*Padded.h d+1)*j)
    (hc : c = 0 ∨ c = 1 ∨ c = 2) (hy : y ∈ G4.candidates c) (outer : List Nat)
    (nd : outer.Nodup) (g : Sample) (root : g.x = c) (endPt : g.y = fixed d y)
    (fp : ∀ v, g.pos (fixed d v) = G4.pt v) (h : Charges d j c outer g.κ) :
    g.part outer ≤ ((allowance d c:Rat)*unit d + unit d/64) * RootSources.dist g := by
  let e := sub (G4.pt y) (G4.pt c)
  have pos : g.pos c = G4.pt c := by
    have x := fp c
    rw [fixed_value,ite_eq_left (by omega : c < 3)] at x
    exact x
  have axis : g.axis = e := by rw [Sample.axis,root,endPt,fp,pos]
  have μ : 0 < G4.mu c := by unfold G4.mu; split <;> decide +kernel
  have good : 0 < dot e (sub RootSources.O (G4.pt c)) :=
    Lean.Grind.Preorder.lt_trans μ (G4.g4_spec _ hc _ hy).1
  have z : 0 ≤ (allowance d c:Rat)*unit d + unit d/64 := by
    have w := unit_pos d
    have := Rat.mul_nonneg (show 0 ≤ (allowance d c:Rat) from Rat.natCast_nonneg) (Rat.le_of_lt w)
    grind
  simp only [Sample.part,RootSources.dist,axis,root,pos]
  apply one_term nd _ (fixed d (L43.baseOf c)) _ (Rat.mul_nonneg z (Rat.le_of_lt good))
  · intro mem
    rw [h.base mem,fp]
    exact baseline_part hj split hc e good
  · intro v hv ne
    rcases h.shape v hv with rfl|b|helper
    · rw [pos]
      unfold dot sub
      grind only
    · contradiction
    have k := h.helper _ hv helper
    obtain ⟨i,hi,rfl⟩ := helper
    rw [fp]
    have a : 1/64 < dot e (sub (G4.pt ((G4.guardOf c).vertexStart + i)) (G4.pt c)) :=
      (G4.g4_spec _ hc _ hy).2.1 i hi
    have b := Rat.mul_nonneg k (show 0 ≤ dot e
      (sub (G4.pt ((G4.guardOf c).vertexStart+i)) (G4.pt c)) by grind)
    unfold dot sub at b ⊢
    grind only

end
end Bridge.Chain.Cuts
