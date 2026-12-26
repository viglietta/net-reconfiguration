module

public import ConvexUnfolding.Nets.PropW.FieldRun

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The field run as a list of step records

`fieldRun` folds the tree steps into a chain of closures; the kernel re-runs the fold for every
evaluation point. `fieldRunT` folds them into a list of step records instead (newest first), and
`readT` reads the field from it exactly as the closure chain does; `readT_fieldRunT` proves the two
fields equal, and `slotOKT_eq` gives the slot test.
-/

@[expose] public section

noncomputable section

namespace ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.FlatData
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity

/-- A step record: face, the two hinge corners, and the three new corner values. -/
abbrev StepRec := Nat × Nat × Nat × Point Rat × Point Rat × Point Rat

/-- The field of a list of step records (newest first). -/
def readT (tab : List StepRec) (h k : Nat) : Point Rat :=
  List.rec (motive := fun _ => Point Rat) (0,0)
    (fun e _ ih => cond (Nat.beq h e.1) (newVals e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2 k) ih)
    tab

theorem readT_nil : readT [] = zeroF := rfl

theorem readT_cons (e : StepRec) (tab : List StepRec) (h k : Nat) :
    readT (e::tab) h k =
      if h = e.1 then newVals e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2 k else readT tab h k := by
  show cond (Nat.beq h e.1) _ _ = _
  by_cases hh : h = e.1
  · simp [hh, Nat.beq_refl]
  · have hb : Nat.beq h e.1 = false := by
      cases e2 : Nat.beq h e.1
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e2) hh
    rw [hb]
    simp only [hh, ↓reduceIte, cond_false]
    rfl

def runStepT (fc : Nat → Tri3) (zf : Step → Point Rat) (tab : List StepRec) (s : Step) :
    List StepRec :=
  (sG s, sKa s, sKb s, hingeA (readT tab) s, hingeB (readT tab) s,
    fstep (zS0 fc s) (zf s) (uS fc s) (hingeA (readT tab) s) (hingeB (readT tab) s)) :: tab

theorem readT_runStepT (fc : Nat → Tri3) (zf : Step → Point Rat) (tab : List StepRec) (s : Step) :
    readT (runStepT fc zf tab s) = runStep fc zf (readT tab) s := by
  funext h k
  rw [runStepT, readT_cons]
  rfl

def fieldRunT (fc : Nat → Tri3) (zf : Step → Point Rat) (ss : List Step) (tab : List StepRec) :
    List StepRec := ss.foldl (runStepT fc zf) tab

theorem readT_fieldRunT (fc : Nat → Tri3) (zf : Step → Point Rat) :
    ∀ (ss : List Step) (tab : List StepRec),
      readT (fieldRunT fc zf ss tab) = fieldRun fc zf ss (readT tab)
  | [], _ => rfl
  | s::ss, tab => by
    simp only [fieldRunT, fieldRun, List.foldl_cons] at *
    rw [← readT_runStepT]
    exact readT_fieldRunT fc zf ss (runStepT fc zf tab s)

/-- `slotOK`, with the field read from the step records. -/
def slotOKT (fc : Nat → Tri3) (ss : List Step) (rp : List (List Nat)) (et : List EtaRec)
    (vr : List VRow) (σ : Nat) : Bool :=
  let U := readT (fieldRunT fc (zS fc σ) ss [])
  rp.all (fun ch => ch.all (fun c => slotTest σ (rowC fc U c) (loPure σ))) &&
  et.all (fun e => slotTest σ (rowC fc U e.1) (etaLo e σ)) &&
  vr.all (fun v => slotTest σ (vrC U v) (vrLo v σ))

theorem slotOKT_eq (fc : Nat → Tri3) (ss : List Step) (rp : List (List Nat)) (et : List EtaRec)
    (vr : List VRow) (σ : Nat) : slotOKT fc ss rp et vr σ = slotOK fc ss rp et vr σ := by
  unfold slotOKT slotOK slotF
  rw [readT_fieldRunT, readT_nil]

end ConvexUnfolding.SectionI.PropW.Rows
