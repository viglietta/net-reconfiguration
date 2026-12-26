module

public import ConvexUnfolding.Nets.Tables.FieldCertificate

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.
# Linearity of the local field recurrence
Independent slot checks combine into the exact parameter-dependent recurrence.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext

def slotAdd (a b : Rat × Q2) : Rat × Q2 := (a.1+b.1,add2 a.2 b.2)
def slotScale (c : Rat) (a : Rat × Q2) : Rat × Q2 := (c*a.1,scale2 c a.2)

def sumPoint : Nat → (Nat → Q2) → Q2
  | 0,_ => (0,0)
  | n+1,f => add2 (sumPoint n f) (f n)

def sumField : Nat → (Nat → Rat × Q2) → Rat × Q2
  | 0,_ => (0,(0,0))
  | n+1,f => slotAdd (sumField n f) (f n)

theorem newField_add (uf vf : Q2 → Q2) (cs ds : Nat → Q2 → Q2)
    (lp : Nat → Q2) (gab : Nat × Nat × Nat) :
    newField (fun p => add2 (uf p) (vf p)) (fun q p => add2 (cs q p) (ds q p)) lp gab=
      slotAdd (newField uf cs lp gab) (newField vf ds lp gab) := by
  unfold newField
  generalize lp gab.2.1=pa
  generalize lp gab.2.2=pb
  generalize dot2 (sub2 pb pa) (sub2 pb pa)=d
  generalize J2 (sub2 pb pa)=v
  apply Prod.ext
  · simp only [slotAdd,add2,sub2,dot2,Rat.div_def]
    grind
  · apply Prod.ext <;> simp only [slotAdd,add2,sub2,dot2,scale2,Rat.div_def] <;> grind

theorem newField_scale (a : Rat) (uf : Q2 → Q2) (cs : Nat → Q2 → Q2)
    (lp : Nat → Q2) (gab : Nat × Nat × Nat) :
    newField (fun p => scale2 a (uf p)) (fun q p => scale2 a (cs q p)) lp gab=
      slotScale a (newField uf cs lp gab) := by
  unfold newField
  generalize lp gab.2.1=pa
  generalize lp gab.2.2=pb
  generalize dot2 (sub2 pb pa) (sub2 pb pa)=d
  generalize J2 (sub2 pb pa)=v
  apply Prod.ext
  · simp only [slotScale,sub2,dot2,scale2,Rat.div_def]
    grind
  · apply Prod.ext <;> simp only [slotScale,sub2,dot2,scale2,Rat.div_def] <;> grind

theorem newField_zero (lp : Nat → Q2) (gab : Nat × Nat × Nat) :
    newField (fun _ => (0,0)) (fun _ _ => (0,0)) lp gab=(0,(0,0)) := by
  unfold newField
  simp only [sub2,dot2,scale2,Rat.sub_self,Rat.zero_mul,
    Rat.div_def,Rat.add_zero]

theorem sumField_congr (f g : Nat → Rat × Q2) :
    ∀ n, (∀ s, s<n → f s=g s) → sumField n f=sumField n g
  | 0,_ => rfl
  | n+1,h => by
    simp only [sumField]
    rw [sumField_congr f g n (fun s hs => h s (by omega)),h n (by omega)]

theorem newField_sum (uf : Nat → Q2 → Q2) (cs : Nat → Nat → Q2 → Q2)
    (lp : Nat → Q2) (gab : Nat × Nat × Nat) : ∀ n,
    newField (fun p => sumPoint n (fun s => uf s p))
      (fun q p => sumPoint n (fun s => cs s q p)) lp gab=
        sumField n (fun s => newField (uf s) (cs s) lp gab)
  | 0 => newField_zero lp gab
  | n+1 => by
    simp only [sumPoint,sumField,newField_add,newField_sum uf cs lp gab n]

def slotValue (cs : Nat → Q2 → Q2) (F : Nat → Rat × Q2) (q : Nat) (p : Q2) : Q2 :=
  add2 (cs q p) (add2 (F q).2 (scale2 (F q).1 (J2 p)))

theorem slotValue_add (cs ds : Nat → Q2 → Q2) (F G : Nat → Rat × Q2) (q : Nat) (p : Q2) :
    slotValue (fun q p => add2 (cs q p) (ds q p)) (fun q => slotAdd (F q) (G q)) q p=
      add2 (slotValue cs F q p) (slotValue ds G q p) := by
  apply Prod.ext <;> simp only [slotValue,slotAdd,add2,scale2] <;> grind

theorem slotValue_scale (a : Rat) (cs : Nat → Q2 → Q2) (F : Nat → Rat × Q2) (q : Nat) (p : Q2) :
    slotValue (fun q p => scale2 a (cs q p)) (fun q => slotScale a (F q)) q p=
      scale2 a (slotValue cs F q p) := by
  apply Prod.ext <;> simp only [slotValue,slotScale,add2,scale2] <;> grind

theorem slotValue_sum (cs : Nat → Nat → Q2 → Q2) (F : Nat → Nat → Rat × Q2) (q : Nat) (p : Q2) :
    ∀ n, slotValue (fun q p => sumPoint n (fun s => cs s q p)) (fun q => sumField n (fun s => F s q)) q p=
      sumPoint n (fun s => slotValue (cs s) (F s) q p)
  | 0 => by simp only [slotValue,sumPoint,sumField,add2,scale2,Rat.zero_mul,Rat.add_zero]
  | n+1 => by
    simp only [sumPoint,sumField,slotValue_add,slotValue_sum cs F q p n]

/-- Independent, locally checked slot recurrences imply their weighted sum. -/
theorem newField_weighted_slots (n : Nat) (w : Nat → Rat)
    (cs : Nat → Nat → Q2 → Q2) (F : Nat → Nat → Rat × Q2)
    (lp : Nat → Q2) (f : Nat) (gab : Nat × Nat × Nat)
    (h : ∀ s, s<n → newField (slotValue (cs s) (F s) f) (cs s) lp gab=F s gab.1) :
    newField
      (slotValue (fun q p => sumPoint n (fun s => scale2 (w s) (cs s q p)))
        (fun q => sumField n (fun s => slotScale (w s) (F s q))) f)
      (fun q p => sumPoint n (fun s => scale2 (w s) (cs s q p))) lp gab=
        sumField n (fun s => slotScale (w s) (F s gab.1)) := by
  have hu : slotValue (fun q p => sumPoint n (fun s => scale2 (w s) (cs s q p)))
      (fun q => sumField n (fun s => slotScale (w s) (F s q))) f=
      (fun p => sumPoint n (fun s => scale2 (w s) (slotValue (cs s) (F s) f p))) := by
    funext p
    rw [slotValue_sum]
    congr 1
    funext s
    exact slotValue_scale (w s) (cs s) (F s) f p
  rw [hu,newField_sum]
  apply sumField_congr
  intro s hs
  rw [newField_scale,h s hs]

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.newField_weighted_slots
