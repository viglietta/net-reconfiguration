module

public import ConvexUnfolding.Nets.Canonical.Verts

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A symbolic representation of the unchanged reflected layout

Each appended point records its rim endpoints and original vertex. The point
evaluation is exactly EXT's reflection formula. Faces are represented by their
index function, avoiding repeated construction of the whole face list during
finite checks. The equivalence with `CanB.layoutV` is proved for every footprint.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

set_option maxRecDepth 100000

abbrev ReflectionCode := Nat × Nat × Nat
abbrev CodeState := List ReflectionCode × (Nat → Tri) × List (List (Nat × Nat))

def codePoint (P : Nat → Q2) (c : ReflectionCode) : Q2 × Nat :=
  (reflectPt (P c.1) (sub2 (P c.2.1) (P c.1)) (P c.2.2), c.2.2)

def codeStep (offset a b : Nat)
    (acc : List ReflectionCode × List (Nat × Nat)) (v : Nat) :
    List ReflectionCode × List (Nat × Nat) :=
  if (acc.2.lookup v).isSome then acc
  else (acc.1 ++ [(a, b, v)], acc.2 ++ [(v, offset + acc.1.length)])

def pointStep (P : Nat → Q2) (nv a b : Nat)
    (acc : List (Q2 × Nat) × List (Nat × Nat)) (v : Nat) :
    List (Q2 × Nat) × List (Nat × Nat) :=
  if (acc.2.lookup v).isSome then acc
  else (acc.1 ++ [codePoint P (a, b, v)], acc.2 ++ [(v, nv + acc.1.length)])

def liftAcc (P : Nat → Q2) (pre : List (Q2 × Nat))
    (acc : List ReflectionCode × List (Nat × Nat)) :
    List (Q2 × Nat) × List (Nat × Nat) :=
  (pre ++ acc.1.map (codePoint P), acc.2)

theorem pointStep_code (P : Nat → Q2) (nv a b : Nat) (pre : List (Q2 × Nat))
    (acc : List ReflectionCode × List (Nat × Nat)) (v : Nat) :
    pointStep P nv a b (liftAcc P pre acc) v =
      liftAcc P pre (codeStep (nv + pre.length) a b acc v) := by
  unfold pointStep codeStep liftAcc
  split <;> simp [List.map_append, List.map_cons, List.map_nil, List.length_append,
    List.length_map, List.append_assoc, Nat.add_assoc]

theorem pointFold_code (P : Nat → Q2) (nv a b : Nat) (pre : List (Q2 × Nat)) :
    ∀ (vs : List Nat) (acc : List ReflectionCode × List (Nat × Nat)),
    vs.foldl (pointStep P nv a b) (liftAcc P pre acc) =
      liftAcc P pre (vs.foldl (codeStep (nv + pre.length) a b) acc)
  | [], _ => rfl
  | v :: vs, acc => by
    rw [List.foldl_cons, pointStep_code, pointFold_code, List.foldl_cons]

def codeState (P : Nat → Q2) (st : CodeState) : LayoutState :=
  (st.1.map (codePoint P), (List.range 1797).map st.2.1, st.2.2)

def codePart (st : CodeState) (t : List Nat × (Nat × Nat) × List Nat) : CodeState :=
  let res := t.2.2.foldl (codeStep (902 + st.1.length) t.2.1.1 t.2.1.2)
    ([], [(t.2.1.1, t.2.1.1), (t.2.1.2, t.2.1.2)])
  (st.1 ++ res.1,
    (fun q => if t.1.contains q then mapTri res.2 (faceF1 q) else st.2.1 q),
    st.2.2 ++ [res.2])

theorem range_map_getD (f : Nat → Tri) (q : Nat) (hq : q < 1797) :
    ((List.range 1797).map f).getD q (0, 0, 0) = f q := by
  rw [getD_lt _ (by simp only [List.length_map, List.length_range]; exact hq)]
  simp only [List.getElem_map, List.getElem_range]

theorem codePart_sound (P : Nat → Q2) (st : CodeState)
    (t : List Nat × (Nat × Nat) × List Nat) :
    reflectPartV P 902 faceF1 (codeState P st) (t.1, t.2.1) t.2.2 =
      codeState P (codePart st t) := by
  have hfold := pointFold_code P 902 t.2.1.1 t.2.1.2 (st.1.map (codePoint P))
    t.2.2 ([], [(t.2.1.1, t.2.1.1), (t.2.1.2, t.2.1.2)])
  simp only [liftAcc, List.map_nil, List.append_nil, List.length_map] at hfold
  unfold reflectPartV codePart codeState
  change
    (let res := t.2.2.foldl (pointStep P 902 t.2.1.1 t.2.1.2)
      (st.1.map (codePoint P), [(t.2.1.1, t.2.1.1), (t.2.1.2, t.2.1.2)])
     (res.1, (List.range ((List.range 1797).map st.2.1).length).map (fun q =>
       if t.1.contains q then mapTri res.2 (faceF1 q)
       else ((List.range 1797).map st.2.1).getD q (0, 0, 0)), st.2.2 ++ [res.2])) = _
  rw [hfold]
  simp only [List.length_map, List.length_range, List.map_append]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  dsimp only
  apply List.map_congr_left
  intro q hq
  rw [range_map_getD st.2.1 q (List.mem_range.mp hq)]

def codeInitial : CodeState := ([], faceF1, [])

def layoutCodes : CodeState := lowPrs.foldl codePart codeInitial

theorem layoutV_code (P : Nat → Q2) : layoutV P = codeState P layoutCodes := by
  have hfold : ∀ (ts : List (List Nat × (Nat × Nat) × List Nat)) (st : CodeState),
      ts.foldl (fun s t => reflectPartV P 902 faceF1 s (t.1, t.2.1) t.2.2)
        (codeState P st) = codeState P (ts.foldl codePart st) := by
    intro ts
    induction ts with
    | nil => intro st; rfl
    | cons t ts ih =>
      intro st
      rw [List.foldl_cons, codePart_sound, ih, List.foldl_cons]
  unfold layoutV layoutCodes
  exact hfold lowPrs codeInitial

theorem layout_face_code (P : Nat → Q2) (q : Nat) (hq : q < 1797) :
    lface (layoutV P) q = layoutCodes.2.1 q := by
  rw [layoutV_code]
  exact range_map_getD layoutCodes.2.1 q hq

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.layoutV_code
#print axioms ConvexUnfolding.SectionJ.Canonical.layout_face_code
