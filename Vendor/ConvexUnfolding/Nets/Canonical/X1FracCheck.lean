module

public import ConvexUnfolding.Nets.Canonical.X1Frac

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The nominal slot vectors of the X1 contacts, checked in fractions

`vOK i` compares the nine stored fractions of `vT` at `i = 3*q+k` with `nomSlotF s q k` by cross
multiplication. The checks run on natural numbers only. `VF` reads the nominal slots from `vT`
where the table has an entry, and `vq_VF` proves that `VF s q k` stands for `nominalSlots s q k`.
-/

@[expose] public noncomputable section

namespace ConvexUnfolding.SectionJ.Canonical.X1F

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ.Canonical.Frac (Fr FrP)

def vAt (i s : Nat) : FrP := ((FastTable.get none vT i).getD []).getD s Frac.zeroP

def vOK (i : Nat) : Bool :=
  (List.range 9).all (fun s => Frac.eqbP (vAt i s) (nomSlotF s (i/3) (i%3)))

set_option maxRecDepth 1000000 in
theorem vT_ok_c0 : vKeys0.all vOK = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem vT_ok_c1 : vKeys1.all vOK = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem vT_ok_c2 : vKeys2.all vOK = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem vT_ok_c3 : vKeys3.all vOK = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem vT_ok_c4 : vKeys4.all vOK = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem vT_ok_c5 : vKeys5.all vOK = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem vT_ok_c6 : vKeys6.all vOK = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem vT_ok_c7 : vKeys7.all vOK = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem vT_ok_c8 : vKeys8.all vOK = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem vT_ok_c9 : vKeys9.all vOK = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem vT_ok_c10 : vKeys10.all vOK = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem vT_ok_c11 : vKeys11.all vOK = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem vT_ok_c12 : vKeys12.all vOK = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem vT_ok_c13 : vKeys13.all vOK = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem vT_ok_c14 : vKeys14.all vOK = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem vT_ok_c15 : vKeys15.all vOK = true := by decide +kernel

theorem vT_ok : vKeys.all vOK = true := by
  simp only [vKeys, List.all_append, vT_ok_c0, vT_ok_c1, vT_ok_c2, vT_ok_c3, vT_ok_c4, vT_ok_c5, vT_ok_c6, vT_ok_c7, vT_ok_c8, vT_ok_c9, vT_ok_c10, vT_ok_c11, vT_ok_c12, vT_ok_c13, vT_ok_c14, vT_ok_c15, Bool.and_self]

def VF (s q k : Nat) : FrP :=
  if s < 9 ∧ k < 3 then
    match FastTable.get none vT (3*q+k) with
    | some v => v.getD s Frac.zeroP
    | none => Frac.ofRatP (nominalSlots s q k)
  else Frac.ofRatP (nominalSlots s q k)

theorem vq_ofRatP (p : Q2) : vq (Frac.ofRatP p) = p := Frac.valP_ofRatP p

theorem vq_VF (s q k : Nat) : vq (VF s q k) = nominalSlots s q k := by
  unfold VF
  split
  · rename_i hsk
    split
    · rename_i v hv
      have hm : 3*q+k ∈ vKeys := by
        rw [← vT_keys]
        exact Classical.byContradiction (fun hn => by
          rw [FastTable.get_of_not_mem none vT _ hn] at hv; cases hv)
      have hok := List.all_eq_true.mp vT_ok _ hm
      unfold vOK at hok
      have he := List.all_eq_true.mp hok s (List.mem_range.mpr hsk.1)
      rw [Frac.eqbP_eq, decide_eq_true_eq] at he
      have h1 : (3*q+k)/3 = q := by omega
      have h2 : (3*q+k)%3 = k := by omega
      rw [h1, h2] at he
      have hva : vAt (3*q+k) s = v.getD s Frac.zeroP := by
        unfold vAt; rw [hv]; rfl
      rw [hva] at he
      show Frac.valP _ = _
      rw [he]
      exact vq_nomSlotF s q k
    · exact vq_ofRatP _
  · exact vq_ofRatP _

end ConvexUnfolding.SectionJ.Canonical.X1F
