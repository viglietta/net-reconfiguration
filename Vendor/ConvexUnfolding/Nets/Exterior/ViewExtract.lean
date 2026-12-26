module

public import ConvexUnfolding.Nets.Exterior.ViewCheck

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered sub-mesh extraction and check of an assembly view (test X2)

Python `assembly_views` builds, from the full body, the
open view mesh of one assembly: its faces in increasing actual order `A`, the body edges with
both faces in `A` (re-indexed into `A`), and the mask "edge is retained" (`R`: the retained
hinges as pairs of actual face indices). `viewMeshA m A R` is that view in Lean.

* `viewW`: registered; input `pairWords (encodeList fws) (pairWords (encodeList
  (m.edges.map edgeWordOf)) (pairWords Aw Rw))` with `Aw = encodeList (A.map ctr)` and
  `Rw = encodeList (R.map (fun q => pairWords (ctr q.1) (ctr q.2)))`;
* `viewW_polyTime : PolyTime viewW`;
* `viewW_spec`: under `Rel2 RepFace fws m.faces` and `∀ a ∈ A, a < m.faces.length`,
  `viewW (...) = [MaskAdapter.check (viewMeshA m A R).1 (viewMeshA m A R).2]`.

The tools: `flatW` (concatenation of a list of words), `idxW` (`List.idxOf` on counters),
`ViewCheck.maskCheckW`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.ExteriorTest.ViewExtract

open Complexity
open ConvexUnfolding.SectionE ConvexUnfolding.SectionG
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionG.EdgeRecords (ctr ctr_length edgeWordOf)
open ConvexUnfolding.SectionG.EdgeWordTools (lenEq lenEq_pair lenEq_polyTime pair_lengths)
open ConvexUnfolding.SectionG.MeshRecords (cmapW cmapW_spec cmapW_polyTime copies copies_length
  copies_polyTime nth_le RepFace rel2_getD)
open ConvexUnfolding.SectionI.ExteriorTest.ViewCheck

/-! ### The view in Lean -/

def isRetA (R : List (Nat × Nat)) (E : MaskAdapter.Edge) : Bool :=
  R.any (fun q => (q.1==E.face0 && q.2==E.face1) || (q.1==E.face1 && q.2==E.face0))

def edgeInA (A : List Nat) (E : MaskAdapter.Edge) : Bool := A.contains E.face0 && A.contains E.face1

def reindex (A : List Nat) (E : MaskAdapter.Edge) : MaskAdapter.Edge :=
  { E with face0 := A.idxOf E.face0, face1 := A.idxOf E.face1 }

/-- Python `assembly_views` for actual faces `A` (increasing) and retained actual pairs `R`. -/
def viewMeshA (m : MaskAdapter.Mesh) (A : List Nat) (R : List (Nat × Nat)) : MaskAdapter.Mesh × List Bool :=
  (⟨A.map (MaskAdapter.faceAt m), (m.edges.filter (edgeInA A)).map (reindex A)⟩,
   (m.edges.filter (edgeInA A)).map (isRetA R))

/-! ### Concatenation -/

def flatW (w : Word) : Word := foldWord appendWord (pairWords [] w)

theorem flatW_polyTime : PolyTime flatW :=
  polyTime_comp (g:=foldWord appendWord)
    (foldWord_polyTime appendWord appendWord_polyTime 1 0 (fun acc x => by simp))
    (pair_const_polyTime _ _ polyTime_id)

theorem foldl_append_eq : ∀ (xs : List Word) (a : Word), xs.foldl (fun a x => a++x) a=a++xs.flatten
  | [], a => by simp
  | x::xs, a => by simp only [List.foldl_cons, List.flatten_cons, foldl_append_eq xs, List.append_assoc]

theorem flatW_spec (xs : List Word) : flatW (encodeList xs)=xs.flatten := by
  simp only [flatW, foldWord_spec, appendWord_pair]
  rw [foldl_append_eq]; simp

theorem pairWords_append (a b c : Word) : pairWords a b++c=pairWords a (b++c) := by
  simp [pairWords]

theorem flatten_filter_enc {α : Type} (p : α → Bool) (h : α → Word) : ∀ xs : List α,
    (xs.map (fun x => if p x then pairWords (h x) [] else [])).flatten=encodeList ((xs.filter p).map h)
  | [] => rfl
  | x::xs => by
    simp only [List.map_cons, List.flatten_cons, List.filter_cons]
    rw [flatten_filter_enc p h xs]
    cases p x
    · simp
    · simp [encodeList, pairWords_append]

theorem flatten_filter_bit {α : Type} (p : α → Bool) (h : α → Bool) : ∀ xs : List α,
    (xs.map (fun x => if p x then [h x] else [])).flatten=(xs.filter p).map h
  | [] => rfl
  | x::xs => by
    simp only [List.map_cons, List.flatten_cons, List.filter_cons]
    rw [flatten_filter_bit p h xs]
    cases p x <;> simp

/-! ### `idxOf` on counters -/

/-- State `pairWords target (pairWords [found] (ctr k))`. -/
def ixStep : Word → Word :=
  condWord (fun w => firstWord (secondWord (firstWord w))) (fun w => firstWord w)
    (condWord (fun w => lenEq (pairWords (firstWord (firstWord w)) (secondWord w)))
      (fun w => pairWords (firstWord (firstWord w)) (pairWords [true] (secondWord (secondWord (firstWord w)))))
      (fun w => pairWords (firstWord (firstWord w)) (pairWords (firstWord (secondWord (firstWord w)))
        (pairWords [] (secondWord (secondWord (firstWord w)))))))

theorem ixStep_polyTime : PolyTime ixStep := by
  have h1 : PolyTime (fun w => firstWord (firstWord w)) := polyTime_comp (g:=firstWord) firstWord_polyTime firstWord_polyTime
  have h2 : PolyTime (fun w => secondWord (firstWord w)) := polyTime_comp (g:=secondWord) secondWord_polyTime firstWord_polyTime
  have h3 : PolyTime (fun w => firstWord (secondWord (firstWord w))) := polyTime_comp (g:=firstWord) firstWord_polyTime h2
  have h4 : PolyTime (fun w => secondWord (secondWord (firstWord w))) := polyTime_comp (g:=secondWord) secondWord_polyTime h2
  exact condWord_polyTime _ _ _ h3 firstWord_polyTime
    (condWord_polyTime _ _ _ (polyTime_comp (g:=lenEq) lenEq_polyTime (pairWith_polyTime _ _ h1 secondWord_polyTime))
      (pairWith_polyTime _ _ h1 (pair_const_polyTime _ _ h4))
      (pairWith_polyTime _ _ h1 (pairWith_polyTime _ _ h3 (pair_const_polyTime _ _ h4))))

theorem ixStep_growth (acc x : Word) : (ixStep (pairWords acc x)).length≤acc.length+0*x.length+5 := by
  have p1 := pair_lengths acc
  have p2 := pair_lengths (secondWord acc)
  simp only [ixStep, condWord_spec, firstWord_pair, secondWord_pair]
  split
  · omega
  · split
    · simp only [Complexity.pairWords_length, List.length_cons, List.length_nil]; omega
    · simp only [Complexity.pairWords_length, List.length_nil]; omega

def idxW (w : Word) : Word :=
  secondWord (secondWord (foldWord ixStep (pairWords (pairWords (firstWord w) (pairWords [false] [])) (secondWord w))))

theorem idxW_polyTime : PolyTime idxW :=
  polyTime_comp (g:=fun w => secondWord (secondWord w))
    (polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime)
    (polyTime_comp (g:=foldWord ixStep) (foldWord_polyTime ixStep ixStep_polyTime 0 5 ixStep_growth)
      (pairWith_polyTime _ _ (pairWith_polyTime _ _ firstWord_polyTime (constWord_polyTime _)) secondWord_polyTime))

theorem ix_found (t : Word) (k : Nat) : ∀ ys : List Nat,
    (ys.map ctr).foldl (fun a x => ixStep (pairWords a x)) (pairWords t (pairWords [true] (ctr k)))=
      pairWords t (pairWords [true] (ctr k))
  | [] => rfl
  | y::ys => by
    simp only [List.map_cons, List.foldl_cons]
    rw [show ixStep (pairWords (pairWords t (pairWords [true] (ctr k))) (ctr y))=pairWords t (pairWords [true] (ctr k)) by
      simp only [ixStep, condWord_spec, firstWord_pair, secondWord_pair, List.headD_cons, ite_true]]
    exact ix_found t k ys

theorem ix_fold (a : Nat) : ∀ (ys : List Nat) (k : Nat),
    (ys.map ctr).foldl (fun acc x => ixStep (pairWords acc x)) (pairWords (ctr a) (pairWords [false] (ctr k)))=
      pairWords (ctr a) (pairWords [ys.contains a] (ctr (k+ys.idxOf a)))
  | [], k => by simp
  | y::ys, k => by
    simp only [List.map_cons, List.foldl_cons]
    by_cases hy : a=y
    · subst hy
      rw [show ixStep (pairWords (pairWords (ctr a) (pairWords [false] (ctr k))) (ctr a))=
          pairWords (ctr a) (pairWords [true] (ctr k)) by
        simp only [ixStep, condWord_spec, firstWord_pair, secondWord_pair, List.headD_cons, Bool.false_eq_true,
          ite_false, lenEq_pair, ctr_length, decide_true, ite_true]]
      rw [ix_found]
      simp
    · rw [show ixStep (pairWords (pairWords (ctr a) (pairWords [false] (ctr k))) (ctr y))=
          pairWords (ctr a) (pairWords [false] (ctr (k+1))) by
        simp only [ixStep, condWord_spec, firstWord_pair, secondWord_pair, List.headD_cons, Bool.false_eq_true,
          ite_false, lenEq_pair, ctr_length, decide_eq_true_eq, hy]
        rfl]
      rw [ix_fold a ys (k+1)]
      have hne : (y==a)=false := by simp; omega
      have hne' : (a==y)=false := by simp; omega
      simp only [List.contains_cons, List.idxOf_cons, hne, hne', Bool.false_or, Bool.false_eq_true, ite_false]
      rw [show k+1+ys.idxOf a=k+(ys.idxOf a+1) by omega]

theorem idxW_spec (a : Nat) (ys : List Nat) : idxW (pairWords (ctr a) (encodeList (ys.map ctr)))=ctr (ys.idxOf a) := by
  simp only [idxW, firstWord_pair, secondWord_pair, foldWord_spec]
  rw [show pairWords [false] []=pairWords [false] (ctr 0) from rfl, ix_fold]
  simp

/-! ### Per-edge outputs -/

/-- Counter-membership test (`anyWith` with length equality). -/
def memW (w : Word) : Word := anyWith (fun v => lenEq (pairWords (firstWord v) (secondWord v))) w

theorem memW_polyTime : PolyTime memW :=
  anyWith_polyTime _ (polyTime_comp (g:=lenEq) lenEq_polyTime (pairWith_polyTime _ _ firstWord_polyTime secondWord_polyTime))

theorem memW_spec (a : Nat) (ys : List Nat) : memW (pairWords (ctr a) (encodeList (ys.map ctr)))=[ys.contains a] := by
  simp only [memW, anyWith_spec, List.any_map, Function.comp_def, firstWord_pair, secondWord_pair, lenEq_pair,
    ctr_length, List.headD_cons]
  congr 1
  rw [List.contains_eq_any_beq]
  apply List.any_congr rfl; intro y
  by_cases h : a=y
  · subst h; simp
  · simp [h]

/-- Retained-pair test on `pairWords (pairWords f0 f1) q`. -/
def rtest : Word → Word :=
  RegisteredBooleanWords.combine (fun a b => a || b)
    (RegisteredBooleanWords.combine (fun a b => a && b)
      (fun v => lenEq (pairWords (firstWord (secondWord v)) (firstWord (firstWord v))))
      (fun v => lenEq (pairWords (secondWord (secondWord v)) (secondWord (firstWord v)))))
    (RegisteredBooleanWords.combine (fun a b => a && b)
      (fun v => lenEq (pairWords (firstWord (secondWord v)) (secondWord (firstWord v))))
      (fun v => lenEq (pairWords (secondWord (secondWord v)) (firstWord (firstWord v)))))

theorem rtest_polyTime : PolyTime rtest := by
  have f1 : PolyTime (fun v => firstWord (secondWord v)) := polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime
  have f2 : PolyTime (fun v => secondWord (secondWord v)) := polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime
  have g1 : PolyTime (fun v => firstWord (firstWord v)) := polyTime_comp (g:=firstWord) firstWord_polyTime firstWord_polyTime
  have g2 : PolyTime (fun v => secondWord (firstWord v)) := polyTime_comp (g:=secondWord) secondWord_polyTime firstWord_polyTime
  have e : ∀ a b : Word → Word, PolyTime a → PolyTime b → PolyTime (fun v => lenEq (pairWords (a v) (b v))) :=
    fun a b ha hb => polyTime_comp (g:=lenEq) lenEq_polyTime (pairWith_polyTime _ _ ha hb)
  exact RegisteredBooleanWords.combine_polyTime _ _ _
    (RegisteredBooleanWords.combine_polyTime _ _ _ (e _ _ f1 g1) (e _ _ f2 g2))
    (RegisteredBooleanWords.combine_polyTime _ _ _ (e _ _ f1 g2) (e _ _ f2 g1))

def pairCtr (q : Nat × Nat) : Word := pairWords (ctr q.1) (ctr q.2)

theorem retW_spec (f0 f1 : Nat) (R : List (Nat × Nat)) :
    anyWith rtest (pairWords (pairWords (ctr f0) (ctr f1)) (encodeList (R.map pairCtr)))=
      [R.any (fun q => (q.1==f0 && q.2==f1) || (q.1==f1 && q.2==f0))] := by
  simp only [anyWith_spec, List.any_map, Function.comp_def, rtest, RegisteredBooleanWords.combine_spec, pairCtr,
    firstWord_pair, secondWord_pair, lenEq_pair, ctr_length, List.headD_cons]
  congr 1

/-- Fields of an edge word `x` in the per-edge input `pairWords (pairWords Aw Rw) x`. -/
def eF0 (w : Word) : Word := firstWord (secondWord w)
def eF1 (w : Word) : Word := firstWord (secondWord (secondWord w))
def eRest (w : Word) : Word := secondWord (secondWord (secondWord w))
def eA (w : Word) : Word := firstWord (firstWord w)
def eR (w : Word) : Word := secondWord (firstWord w)

def keepW (w : Word) : Word :=
  RegisteredBooleanWords.combine (fun a b => a && b) (fun w => memW (pairWords (eF0 w) (eA w)))
    (fun w => memW (pairWords (eF1 w) (eA w))) w

def newEW (w : Word) : Word :=
  pairWords (idxW (pairWords (eF0 w) (eA w))) (pairWords (idxW (pairWords (eF1 w) (eA w))) (eRest w))

def edgePart : Word → Word := condWord keepW (fun w => pairWords (newEW w) []) (constWord [])
def maskPart : Word → Word := condWord keepW (fun w => anyWith rtest (pairWords (pairWords (eF0 w) (eF1 w)) (eR w)))
  (constWord [])

theorem fields_polyTime : PolyTime eF0 ∧ PolyTime eF1 ∧ PolyTime eRest ∧ PolyTime eA ∧ PolyTime eR := by
  have s2 : PolyTime (fun w => secondWord (secondWord w)) := polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime
  refine ⟨polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime,
    polyTime_comp (g:=firstWord) firstWord_polyTime s2,
    polyTime_comp (g:=secondWord) secondWord_polyTime s2,
    polyTime_comp (g:=firstWord) firstWord_polyTime firstWord_polyTime,
    polyTime_comp (g:=secondWord) secondWord_polyTime firstWord_polyTime⟩

theorem keepW_polyTime : PolyTime keepW := by
  obtain ⟨h0, h1, _, hA, _⟩ := fields_polyTime
  exact RegisteredBooleanWords.combine_polyTime _ _ _
    (polyTime_comp (g:=memW) memW_polyTime (pairWith_polyTime _ _ h0 hA))
    (polyTime_comp (g:=memW) memW_polyTime (pairWith_polyTime _ _ h1 hA))

theorem edgePart_polyTime : PolyTime edgePart := by
  obtain ⟨h0, h1, hr, hA, _⟩ := fields_polyTime
  exact condWord_polyTime _ _ _ keepW_polyTime
    (pairWith_polyTime _ _ (pairWith_polyTime _ _
      (polyTime_comp (g:=idxW) idxW_polyTime (pairWith_polyTime _ _ h0 hA))
      (pairWith_polyTime _ _ (polyTime_comp (g:=idxW) idxW_polyTime (pairWith_polyTime _ _ h1 hA)) hr))
      (constWord_polyTime _))
    (constWord_polyTime _)

theorem maskPart_polyTime : PolyTime maskPart := by
  obtain ⟨h0, h1, _, _, hR⟩ := fields_polyTime
  exact condWord_polyTime _ _ _ keepW_polyTime
    (polyTime_comp (g:=anyWith rtest) (anyWith_polyTime _ rtest_polyTime)
      (pairWith_polyTime _ _ (pairWith_polyTime _ _ h0 h1) hR))
    (constWord_polyTime _)

/-! ### Assembling the view input -/

/-- Bound word for the per-edge maps. -/
def bndE (w : Word) : Word := pairWords (copies 4 (firstWord w)) (pairWords (secondWord w) (secondWord w))

theorem bndE_polyTime : PolyTime bndE :=
  pairWith_polyTime _ _ (copies_polyTime 4 _ firstWord_polyTime) (pairWith_polyTime _ _ secondWord_polyTime secondWord_polyTime)

theorem bndE_len (c x : Word) : (bndE (pairWords c x)).length≤16*c.length+3*x.length+11 := by
  simp only [bndE, firstWord_pair, secondWord_pair, Complexity.pairWords_length, copies_length]; omega

/-- Input `pairWords F (pairWords E (pairWords Aw Rw))`. -/
def facesOut (w : Word) : Word :=
  cmapW (fun v => nthWord v) (fun v => firstWord v) (pairWords (firstWord w) (firstWord (secondWord (secondWord w))))

def ctxOf (w : Word) : Word := secondWord (secondWord w)

def edgesOut (w : Word) : Word := flatW (cmapW edgePart bndE (pairWords (ctxOf w) (firstWord (secondWord w))))
def masksOut (w : Word) : Word := flatW (cmapW maskPart bndE (pairWords (ctxOf w) (firstWord (secondWord w))))

/-- **Registered X2 check of one assembly view.** -/
def viewW (w : Word) : Word := maskCheckW (pairWords (facesOut w) (pairWords (edgesOut w) (masksOut w)))

theorem viewW_polyTime : PolyTime viewW := by
  have hc : PolyTime ctxOf := polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime
  have hE : PolyTime (fun w => firstWord (secondWord w)) := polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime
  have hF : PolyTime facesOut :=
    polyTime_comp (g:=cmapW (fun v => nthWord v) (fun v => firstWord v))
      (cmapW_polyTime _ _ nthWord_polyTime firstWord_polyTime 1 0 0 (fun c x => by simp))
      (pairWith_polyTime _ _ firstWord_polyTime (polyTime_comp (g:=firstWord) firstWord_polyTime hc))
  have hEd : PolyTime edgesOut :=
    polyTime_comp (g:=flatW) flatW_polyTime (polyTime_comp (g:=cmapW edgePart bndE)
      (cmapW_polyTime _ _ edgePart_polyTime bndE_polyTime 16 3 11 bndE_len) (pairWith_polyTime _ _ hc hE))
  have hM : PolyTime masksOut :=
    polyTime_comp (g:=flatW) flatW_polyTime (polyTime_comp (g:=cmapW maskPart bndE)
      (cmapW_polyTime _ _ maskPart_polyTime bndE_polyTime 16 3 11 bndE_len) (pairWith_polyTime _ _ hc hE))
  exact polyTime_comp (g:=maskCheckW) maskCheckW_polyTime (pairWith_polyTime _ _ hF (pairWith_polyTime _ _ hEd hM))

/-! ### Meaning -/

def viewInput (fws : List Word) (m : MaskAdapter.Mesh) (A : List Nat) (R : List (Nat × Nat)) : Word :=
  pairWords (encodeList fws) (pairWords (encodeList (m.edges.map edgeWordOf))
    (pairWords (encodeList (A.map ctr)) (encodeList (R.map pairCtr))))

theorem rel2_map (m : MaskAdapter.Mesh) (fws : List Word) (hf : PairOverlap.Rel2 RepFace fws m.faces) :
    ∀ A : List Nat, (∀ a, a∈A → a<m.faces.length) →
      PairOverlap.Rel2 RepFace (A.map (fun a => fws.getD a [])) (A.map (MaskAdapter.faceAt m))
  | [], _ => PairOverlap.Rel2.nil
  | a::A, h => by
    simp only [List.map_cons]
    have ha := h a (by simp)
    have hface : MaskAdapter.faceAt m a=m.faces[a] := by
      simp [MaskAdapter.faceAt, List.getD_eq_getElem?_getD, ha]
    refine PairOverlap.Rel2.cons ?_ (rel2_map m fws hf A (fun b hb => h b (by simp [hb])))
    rw [hface]; exact rel2_getD hf a ha


def ctxW (A : List Nat) (R : List (Nat × Nat)) : Word :=
  pairWords (encodeList (A.map ctr)) (encodeList (R.map pairCtr))

theorem keep_eq (A : List Nat) (R : List (Nat × Nat)) (E : MaskAdapter.Edge) :
    (keepW (pairWords (ctxW A R) (edgeWordOf E))).headD false=edgeInA A E := by
  simp only [keepW, RegisteredBooleanWords.combine_spec, eF0, eF1, eA, ctxW, edgeWordOf, firstWord_pair,
    secondWord_pair, memW_spec, List.headD_cons, edgeInA]

theorem newE_eq (A : List Nat) (R : List (Nat × Nat)) (E : MaskAdapter.Edge) :
    newEW (pairWords (ctxW A R) (edgeWordOf E))=edgeWordOf (reindex A E) := by
  simp only [newEW, eF0, eF1, eA, eRest, ctxW, edgeWordOf, firstWord_pair, secondWord_pair, idxW_spec, reindex]

theorem ret_eq (A : List Nat) (R : List (Nat × Nat)) (E : MaskAdapter.Edge) :
    anyWith rtest (pairWords (pairWords (eF0 (pairWords (ctxW A R) (edgeWordOf E)))
      (eF1 (pairWords (ctxW A R) (edgeWordOf E)))) (eR (pairWords (ctxW A R) (edgeWordOf E))))=[isRetA R E] := by
  simp only [eF0, eF1, eR, ctxW, edgeWordOf, firstWord_pair, secondWord_pair]
  rw [retW_spec]; rfl

theorem edgePart_eq (A : List Nat) (R : List (Nat × Nat)) (E : MaskAdapter.Edge) :
    edgePart (pairWords (ctxW A R) (edgeWordOf E))=
      if edgeInA A E then pairWords (edgeWordOf (reindex A E)) [] else [] := by
  rw [edgePart, condWord_spec, keep_eq, newE_eq]; rfl

theorem maskPart_eq (A : List Nat) (R : List (Nat × Nat)) (E : MaskAdapter.Edge) :
    maskPart (pairWords (ctxW A R) (edgeWordOf E))=if edgeInA A E then [isRetA R E] else [] := by
  rw [maskPart, condWord_spec, keep_eq, ret_eq]; rfl

theorem enc_len (A : List Nat) : A.length≤(encodeList (A.map ctr)).length := by
  induction A with
  | nil => simp
  | cons b B ih => simp only [List.map_cons, encodeList, Complexity.pairWords_length, List.length_cons]; omega

theorem edgePart_len (A : List Nat) (R : List (Nat × Nat)) (E : MaskAdapter.Edge) :
    (edgePart (pairWords (ctxW A R) (edgeWordOf E))).length≤(bndE (pairWords (ctxW A R) (edgeWordOf E))).length := by
  rw [edgePart_eq]
  split
  · next hk =>
    have h0 : A.idxOf E.face0<A.length := List.idxOf_lt_length_of_mem (by simp [edgeInA] at hk; exact hk.1)
    have h1 : A.idxOf E.face1<A.length := List.idxOf_lt_length_of_mem (by simp [edgeInA] at hk; exact hk.2)
    have he := enc_len A
    simp only [bndE, firstWord_pair, secondWord_pair, Complexity.pairWords_length, copies_length, edgeWordOf,
      reindex, ctr_length, List.length_nil, ctxW]
    omega
  · simp

theorem maskPart_len (A : List Nat) (R : List (Nat × Nat)) (E : MaskAdapter.Edge) :
    (maskPart (pairWords (ctxW A R) (edgeWordOf E))).length≤(bndE (pairWords (ctxW A R) (edgeWordOf E))).length := by
  rw [maskPart_eq]
  split
  · simp only [bndE, firstWord_pair, secondWord_pair, Complexity.pairWords_length, copies_length, List.length_cons,
      List.length_nil]; omega
  · simp

theorem viewW_spec (m : MaskAdapter.Mesh) (fws : List Word) (A : List Nat) (R : List (Nat × Nat))
    (hf : PairOverlap.Rel2 RepFace fws m.faces) (hA : ∀ a, a∈A → a<m.faces.length) :
    viewW (viewInput fws m A R)=[MaskAdapter.check (viewMeshA m A R).1 (viewMeshA m A R).2] := by
  have hfaces : facesOut (viewInput fws m A R)=encodeList (A.map (fun a => fws.getD a [])) := by
    simp only [facesOut, viewInput, firstWord_pair, secondWord_pair]
    rw [cmapW_spec _ _ _ _ (fun x _ => by simp only [firstWord_pair]; exact nth_le _ _), List.map_map]
    congr 1; apply List.map_congr_left; intro a _; simp [nthWord_spec]
  have hctx : ctxOf (viewInput fws m A R)=ctxW A R := by simp [ctxOf, viewInput, ctxW]
  have hE : firstWord (secondWord (viewInput fws m A R))=encodeList (m.edges.map edgeWordOf) := by
    simp [viewInput]
  have hedges : edgesOut (viewInput fws m A R)=encodeList (((m.edges.filter (edgeInA A)).map (reindex A)).map edgeWordOf) := by
    rw [edgesOut, hctx, hE, cmapW_spec _ _ _ _ (fun x hx => by
      obtain ⟨E, _, rfl⟩ := List.mem_map.mp hx; exact edgePart_len A R E), List.map_map, flatW_spec]
    have : m.edges.map ((fun x => edgePart (pairWords (ctxW A R) x)) ∘ edgeWordOf)=
        m.edges.map (fun E => if edgeInA A E then pairWords (edgeWordOf (reindex A E)) [] else []) := by
      apply List.map_congr_left; intro E _; simp only [Function.comp]; exact edgePart_eq A R E
    rw [this, flatten_filter_enc, List.map_map]; rfl
  have hmasks : masksOut (viewInput fws m A R)=(m.edges.filter (edgeInA A)).map (isRetA R) := by
    rw [masksOut, hctx, hE, cmapW_spec _ _ _ _ (fun x hx => by
      obtain ⟨E, _, rfl⟩ := List.mem_map.mp hx; exact maskPart_len A R E), List.map_map, flatW_spec]
    have : m.edges.map ((fun x => maskPart (pairWords (ctxW A R) x)) ∘ edgeWordOf)=
        m.edges.map (fun E => if edgeInA A E then [isRetA R E] else []) := by
      apply List.map_congr_left; intro E _; simp only [Function.comp]; exact maskPart_eq A R E
    rw [this, flatten_filter_bit]
  rw [viewW, hfaces, hedges, hmasks,
    show (m.edges.filter (edgeInA A)).map (reindex A)=(viewMeshA m A R).1.edges from rfl,
    show (m.edges.filter (edgeInA A)).map (isRetA R)=(viewMeshA m A R).2 from rfl]
  exact maskCheckW_spec (viewMeshA m A R).1 _ _ (rel2_map m fws hf A hA)

end ConvexUnfolding.SectionI.ExteriorTest.ViewExtract
