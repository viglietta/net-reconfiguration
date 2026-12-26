module

public import ConvexUnfolding.Nets.Tables.SlotRun

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Exact reconstruction of the eleven nominal coefficient slots

The coefficients are uniquely determined by the literal row function at zero
and the positive/negative coordinate units. This supplies the exact semantic
interface for a compact coefficient certificate without storing all rationals.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT

def slotConstant (F : (Nat → Rat) → Rat) : Rat := F reliefZero
def slotLinear (F : (Nat → Rat) → Rat) (j : Nat) : Rat :=
  (F (reliefUnit j 1)-F (reliefUnit j (-1)))/2
def slotSquare (F : (Nat → Rat) → Rat) (j : Nat) : Rat :=
  (F (reliefUnit j 1)+F (reliefUnit j (-1)))/2-F reliefZero

theorem separatePoly_zero (c : Rat) (b q : Nat → Rat) :
    c+psum 5 (fun j => b j*reliefZero j+q j*reliefZero j*reliefZero j)=c := by
  rw [psum_zero' 5 _ (fun _ _ => by unfold reliefZero; grind)]
  grind

theorem separatePoly_unit (c : Rat) (b q : Nat → Rat) (j : Nat) (hj : j<5) (s : Rat) :
    c+psum 5 (fun k => b k*reliefUnit j s k+q k*reliefUnit j s k*reliefUnit j s k)=
      c+b j*s+q j*s*s := by
  rw [psum_eq_single 5 j _ hj (fun k _ hk => by unfold reliefUnit; simp only [hk,ite_false]; grind)]
  simp only [reliefUnit,ite_true]
  grind

theorem separateQuad_slots {F : (Nat → Rat) → Rat} (hF : SeparateQuad F) (t : Nat → Rat) :
    F t=slotConstant F+psum 5 (fun j => slotLinear F j*t j+slotSquare F j*t j*t j) := by
  obtain ⟨c,b,q,he⟩ := hF
  have hz : F reliefZero=c := (he reliefZero).trans (separatePoly_zero c b q)
  have hu : ∀ j, j<5 → ∀ s, F (reliefUnit j s)=c+b j*s+q j*s*s :=
    fun j hj s => (he _).trans (separatePoly_unit c b q j hj s)
  have hb : ∀ j, j<5 → slotLinear F j=b j := by
    intro j hj
    unfold slotLinear
    rw [hu j hj 1,hu j hj (-1)]
    grind
  have hq : ∀ j, j<5 → slotSquare F j=q j := by
    intro j hj
    unfold slotSquare
    rw [hu j hj 1,hu j hj (-1),hz]
    grind
  unfold slotConstant
  rw [he t,hz]
  congr 1
  exact psum_congr 5 _ _ (fun j hj => by rw [hb j hj,hq j hj])

theorem separateQuad_eq_of_slots {F G : (Nat → Rat) → Rat}
    (hF : SeparateQuad F) (hG : SeparateQuad G)
    (h0 : F reliefZero=G reliefZero)
    (hp : ∀ j, j<5 → F (reliefUnit j 1)=G (reliefUnit j 1))
    (hm : ∀ j, j<5 → F (reliefUnit j (-1))=G (reliefUnit j (-1))) : F=G := by
  funext t
  rw [separateQuad_slots hF t,separateQuad_slots hG t]
  unfold slotConstant slotLinear slotSquare
  rw [h0]
  congr 1
  exact psum_congr 5 _ _ (fun j hj => by rw [hp j hj,hm j hj])

/-- Vanishing of all five linear coefficients is exactly coordinate evenness. -/
theorem slotLinear_eq_zero_iff (F : (Nat → Rat) → Rat) (j : Nat) :
    slotLinear F j=0 ↔ F (reliefUnit j 1)=F (reliefUnit j (-1)) := by
  unfold slotLinear
  grind

theorem separateQuad_diagonal {F : (Nat → Rat) → Rat} (hF : SeparateQuad F)
    (heven : ∀ j, j<5 → F (reliefUnit j 1)=F (reliefUnit j (-1))) (t : Nat → Rat) :
    F t=slotConstant F+psum 5 (fun j => slotSquare F j*t j*t j) := by
  rw [separateQuad_slots hF t]
  congr 1
  exact psum_congr 5 _ _ (fun j hj => by
    rw [(slotLinear_eq_zero_iff F j).mpr (heven j hj)]
    grind)

/-- Reconstruction uses the actual nominal row, with the same geometry and selector. -/
theorem rowValue_eleven_slots (P : Nat → Q2) (H : (Nat → Rat) → Nat → Rat)
    (nu : Rat) (O : Q2) (N : Nat) (e : List Bool)
    (hc : ∀ q p, SeparateQuad2 (fun t => capS P (H t) N (layoutOf P N e) q p))
    (f g : Nat) (r : Row) (t : Nat → Rat) :
    rowValue P (H t) nu O N e f g r=
      slotConstant (fun a => rowValue P (H a) nu O N e f g r)+
      psum 5 (fun j => slotLinear (fun a => rowValue P (H a) nu O N e f g r) j*t j+
        slotSquare (fun a => rowValue P (H a) nu O N e f g r) j*t j*t j) :=
  separateQuad_slots (rowValue_separateQuad P H nu O N e hc f g r) t

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.separateQuad_slots
#print axioms ConvexUnfolding.SectionJ.Registered.separateQuad_eq_of_slots
#print axioms ConvexUnfolding.SectionJ.Registered.rowValue_eleven_slots
