module

public import ConvexUnfolding.Nets.Tables.SlotEdgeLabels

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Face codes and canonical hinge labels with `Nat.beq` scans

`Canonical.codeFace` and `canonicalHingeLab` scan the lower parts with `List.contains` and the
vertex maps with `List.lookup`, which the kernel evaluates through `DecidableEq Nat` at every
entry. `codeFaceN` and `canonicalHingeLabN` are the same functions with the scans written with
the list recursor and `Nat.beq`; `codeFaceN_eq` and `canonicalHingeLabN_eq` prove them equal.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered.CanonicalData
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionJ.Canonical

/-- `l.contains q`, by `Nat.beq`. -/
noncomputable def elemN (q : Nat) (l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a _ ih => Nat.beq q a || ih) l

theorem elemN_eq (q : Nat) : ∀ l : List Nat, elemN q l = l.contains q
  | [] => rfl
  | a::l => by
    show (Nat.beq q a || elemN q l) = _
    rw [elemN_eq q l]
    by_cases h : q = a
    · subst h; simp [Nat.beq_refl]
    · have hb : Nat.beq q a = false := by
        cases e : Nat.beq q a
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true e) h
      simp [hb, h]

/-- `l.lookup q`, by `Nat.beq`. -/
noncomputable def lookupN (q : Nat) (l : List (Nat × Nat)) : Option Nat :=
  List.rec (motive := fun _ => Option Nat) none (fun p _ ih => cond (Nat.beq q p.1) (some p.2) ih) l

theorem lookupN_eq (q : Nat) : ∀ l : List (Nat × Nat), lookupN q l = l.lookup q
  | [] => rfl
  | (k,b)::l => by
    show cond (Nat.beq q k) (some b) (lookupN q l) = _
    rw [lookupN_eq q l]
    by_cases h : q = k
    · subst h; simp [Nat.beq_refl, List.lookup]
    · have hb : Nat.beq q k = false := by
        cases e : Nat.beq q k
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true e) h
      have hq : (q == k) = false := beq_eq_false_iff_ne.mpr h
      simp [hb, List.lookup, hq]

noncomputable def mapTriN (mp : List (Nat × Nat)) (t : Tri) : Tri :=
  ((lookupN t.1 mp).getD t.1, (lookupN t.2.1 mp).getD t.2.1, (lookupN t.2.2 mp).getD t.2.2)

theorem mapTriN_eq (mp : List (Nat × Nat)) (t : Tri) :
    mapTriN mp t = SectionI.Ext.mapTri mp t := by
  simp only [mapTriN, lookupN_eq]; rfl

/-- `Canonical.codeFace`, with `Nat.beq` scans. -/
noncomputable def codeFaceN (q : Nat) : Tri :=
  if elemN q (lowerEntry 5).1 then mapTriN vertexMap5 (CanB.faceF1 q)
  else if elemN q (lowerEntry 4).1 then mapTriN vertexMap4 (CanB.faceF1 q)
  else if elemN q (lowerEntry 3).1 then mapTriN vertexMap3 (CanB.faceF1 q)
  else if elemN q (lowerEntry 2).1 then mapTriN vertexMap2 (CanB.faceF1 q)
  else if elemN q (lowerEntry 1).1 then mapTriN vertexMap1 (CanB.faceF1 q)
  else if elemN q (lowerEntry 0).1 then mapTriN vertexMap0 (CanB.faceF1 q)
  else CanB.faceF1 q

theorem codeFaceN_eq : codeFaceN = Canonical.codeFace := by
  funext q
  simp only [codeFaceN, Canonical.codeFace, codeS6, codeS5, codeS4, codeS3, codeS2, codeS1,
    codeS0, tablePart, codeInitial, elemN_eq, mapTriN_eq]

/-- The index of the first part containing `f`, by `Nat.beq` scans. -/
noncomputable def partIdxN (parts : List (List Nat)) (f : Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun p _ ih => cond (elemN f p) 0 (ih+1)) parts

theorem partIdxN_eq (f : Nat) : ∀ parts : List (List Nat),
    partIdxN parts f = ExteriorTest.UnionFind.partIdx parts f
  | [] => rfl
  | p::ps => by
    show cond (elemN f p) 0 (partIdxN ps f + 1) = _
    rw [partIdxN_eq f ps, elemN_eq]
    unfold ExteriorTest.UnionFind.partIdx
    rw [List.findIdx_cons]
    cases p.contains f <;> rfl

noncomputable def mpfN (m : List (Nat × Nat)) (v : Nat) : Nat := (lookupN v m).getD v

/-- `canonicalHingeLab`, with `Nat.beq` scans. -/
noncomputable def canonicalHingeLabN (x : Nat) : Nat × Nat :=
  if 561≤(I0 x).1 ∧ 561≤(I0 x).2 then
    edgeOf (mpfN (Canonical.codeS6.2.2.getD
      (partIdxN (CanB.lowPrs.map (·.1)) (I0 x).1) []) (X1H.lab 1 x).1)
      (mpfN (Canonical.codeS6.2.2.getD
      (partIdxN (CanB.lowPrs.map (·.1)) (I0 x).1) []) (X1H.lab 1 x).2)
  else X1H.lab 1 x

theorem canonicalHingeLabN_eq : canonicalHingeLabN = canonicalHingeLab := by
  funext x
  simp only [canonicalHingeLabN, canonicalHingeLab, partIdxN_eq, mpfN, lookupN_eq]
  rfl

end ConvexUnfolding.SectionJ.Registered.CanonicalData
