module

public import ConvexUnfolding.Nets.Exterior.UnionFind
public import ConvexUnfolding.Nets.Body.Interface
public import ConvexUnfolding.Machines.RegisteredWordViews
public import ConvexUnfolding.Machines.RegisteredSelection

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# EXT of the interface: `x2`, `acc`, `extWOf` (with `x1` as a parameter)

Defined and proved here:

* `dtree`, `dtree_spec`, `dtree_polyTime`: every function of the first `k` bits of a word is
  computed by a registered program (a depth-`k` decision tree built from `condWord`,
  `headWord`, `tailWord`, `constWord`); `PolyTime` is proved by induction on `k`, nothing is
  evaluated. For `k = 2698` the machine is astronomically large but of constant size, exactly
  like the inherited `Reduction.Normalizer.normalizerW` (a `2^2697`-fold unrolling);
* `decode_indep`: `ExteriorDecode.decode N e = decode 1 e` for every `N ≥ 1`;
* `decW`, `decW_polyTime`, `decW_spec`: the registered decoder bit on `pairWords x e`;
* **`x2 m N e`** (Interface name and type): Python `assembly_views` + `assembly_nonoverlap`
  (test X2) on the mesh `m` of the body with `N` sources: the 1800 fixed faces (1797
  source-free faces and the three restored source faces `0, 1, 2N` of `fullFaces N`), the
  retained hinges (the retained exterior labels and the hinge `(2, 285)`), Python
  `tree_parts` (`UnionFind.ufTreeParts`) giving two assemblies with the boundary faces at the
  right ports, and for each assembly the open view mesh (actual face index = position of the
  sorted label triple among the lexicographically sorted triples, Python `face_order_map`),
  checked by the inherited `MaskAdapter.check` (= `DeterministicTreeChecker`:
  `candidate` layout, `checkTree`, metrics, `checkLayout`);
* `accP x1`, `extWOfP x1W x2W bodyW` with `extWOfP_polyTime`, `extWOfP_meaning`,
  `extWOfP_decodes`: the Interface names `acc`, `extWOf`, `extWOf_polyTime`,
  `extWOf_meaning`, `extWOf_decodes`, with the not-yet-available ingredients as explicit
  parameters (see below).

Not done here (explicit parameters):

* **X1** (`cross_assembly_acceptance`: reflected flat layout, contact classification,
  `nominal_values` at the selected reliefs of `Con.reference coeffHeight x`,
  `classify_first_order`) has **no Lean definition** in this module; it enters as the
  parameter `x1 : W → W → Bool` and its registered program `x1W` with hypotheses
  `PolyTime x1W` and `(x1W (pairWords x e)).headD false = x1 x e`;
* the registered program `x2W` for `x2` is a parameter with `PolyTime x2W` and
  `(x2W (pairWords x (pairWords bits e))).headD false = (match parseMesh bits with
  | some m => x2 m (srcN x) e | none => false)`;
* `coeffHeight`, `heightW` (Interface EXT names) are not provided.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Ext

open Complexity
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps ConvexUnfolding.SectionE.RegisteredWordViews
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionI.Interface (W srcN srcN_of_parse)

/-! ### Registered functions of a bounded prefix -/

/-- Nonempty test: `pairWords w []` starts with `true` iff `w ≠ []`. -/
def nonemptyW (w : Word) : Word := headWord (pairWith (fun w => w) RegisteredBooleanWords.emptyWord w)

theorem nonemptyW_spec (w : Word) : (nonemptyW w).headD false=!w.isEmpty := by
  unfold nonemptyW
  rw [headWord_spec]
  cases w <;> simp [pairWith, RegisteredBooleanWords.emptyWord, pairWords, List.replicate_succ]

theorem nonemptyW_polyTime : PolyTime nonemptyW :=
  polyTime_comp (g:=headWord) headWord_polyTime
    (pairWith_polyTime _ _ polyTime_id RegisteredBooleanWords.emptyWord_polyTime)

/-- Depth-`k` decision tree computing `f` on the first `k` bits. -/
def dtree : Nat → (Word → Word) → Word → Word
  | 0, f => constWord (f [])
  | k+1, f => condWord nonemptyW
      (condWord headWord (fun w => dtree k (fun u => f (true::u)) (tailWord w))
        (fun w => dtree k (fun u => f (false::u)) (tailWord w)))
      (constWord (f []))

theorem dtree_spec : ∀ (k : Nat) (f : Word → Word) (w : Word), dtree k f w=f (w.take k)
  | 0, f, w => by simp [dtree, constWord]
  | k+1, f, w => by
    simp only [dtree, condWord_spec, nonemptyW_spec, headWord_spec]
    cases w with
    | nil => simp [constWord]
    | cons b u =>
      cases b <;> simp [tailWord, dtree_spec k]

theorem dtree_polyTime : ∀ (k : Nat) (f : Word → Word), PolyTime (dtree k f)
  | 0, _ => constWord_polyTime _
  | k+1, f => condWord_polyTime _ _ _ nonemptyW_polyTime
      (condWord_polyTime _ _ _ headWord_polyTime
        (polyTime_comp (g:=dtree k (fun u => f (true::u))) (dtree_polyTime k _) tailWord_polyTime)
        (polyTime_comp (g:=dtree k (fun u => f (false::u))) (dtree_polyTime k _) tailWord_polyTime))
      (constWord_polyTime _)

/-! ### `decode` does not depend on `N ≥ 1` -/

theorem idxOf_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (g : α → β)
    (hg : ∀ a b, g a=g b → a=b) (a : α) : ∀ (l : List α), (l.map g).idxOf (g a)=l.idxOf a
  | [] => rfl
  | x::l => by
    simp only [List.map_cons, List.idxOf_cons]
    rw [idxOf_map_inj g hg a l]
    by_cases h : x=a
    · subst h; simp
    · have : g x≠g a := fun he => h (hg _ _ he)
      simp [h, this]

theorem bitEdge_eq (N : Nat) (e : List Bool) (d : Nat × Nat) :
    bitEdge N e d=bit e (extEdgesLit.idxOf d) := by
  unfold bitEdge extEdges
  rw [idxOf_map_inj (shiftPair N) (fun _ _ h => shiftPair_eq.mp h)]

theorem isPortIdx_eq (N x : Nat) : isPortIdx N x=isPortIdx 1 x := by
  unfold isPortIdx
  rw [port_eq N 0 (by decide), port_eq N 1 (by decide), port_eq N 2 (by decide),
    port_eq 1 0 (by decide), port_eq 1 1 (by decide), port_eq 1 2 (by decide)]

theorem filterMap_congr' {α β : Type} (f g : α → Option β) : ∀ (l : List α), (∀ x, x∈l → f x=g x) →
    l.filterMap f=l.filterMap g
  | [], _ => rfl
  | x::l, h => by
    simp only [List.filterMap_cons]
    rw [h x (by simp), filterMap_congr' f g l (fun y hy => h y (by simp [hy]))]

theorem selEdges_eq (N : Nat) (e : List Bool) (V : Nat → Bool) : selEdges N e V=selEdges 1 e V := by
  unfold selEdges
  apply filterMap_congr'
  intro x hx
  have hx' := List.mem_range.mp hx
  rw [isPortIdx_eq N x]
  cases hp : isPortIdx 1 x
  · have hnp : isPortB (E0 x)=false := by
      rw [← isPortIdx_eq N x] at hp
      exact nonport_of_ne N x hx' (isPortIdx_false N hp)
    rw [locEnds_nonport N x hx' hnp, locEnds_nonport 1 x hx' hnp]
  · simp

theorem rimIdx_eq (N a : Nat) : rimIdx N a=rimIdx 1 a := by
  unfold rimIdx extEdges
  rw [idxOf_map_inj (shiftPair N) (fun _ _ h => shiftPair_eq.mp h),
    idxOf_map_inj (shiftPair 1) (fun _ _ h => shiftPair_eq.mp h)]

theorem lowerRim_eq (N a : Nat) (ha : a<6) : lowerRim N a=lowerRim 1 a := by
  unfold lowerRim
  rw [rimIdx_eq N a]
  have hidx : rimIdx 1 a=extEdgesLit.idxOf (rimEdge a) := by
    unfold rimIdx extEdges; rw [idxOf_map_inj (shiftPair 1) (fun _ _ h => shiftPair_eq.mp h)]
  have hr : ∀ b, b<6 → extEdgesLit.idxOf (rimEdge b)<2697 ∧ isPortB (rimEdge b)=false := by
    have h := rims_ok
    intro b hb
    have hb' : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 := by omega
    rcases hb' with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [List.map, List.range, List.range.loop, List.cons.injEq] at h <;>
      refine ⟨by omega, by decide⟩
  obtain ⟨hlt, hnp⟩ := hr a ha
  have hE : E0 (extEdgesLit.idxOf (rimEdge a))=rimEdge a := by
    rw [E0_eq]; rw [getD_lt _ (by have := lengths_ok.1; omega)]; exact List.getElem_idxOf _
  rw [hidx, locEnds_nonport N _ hlt (by rw [hE]; exact hnp), locEnds_nonport 1 _ hlt (by rw [hE]; exact hnp)]

theorem poFace_eq1 (N : Nat) (hN : 1≤N) (c : Nat) (hc : c<3) : poFace N c=poFace 1 c := by
  rw [poFace_eq N hN c hc, poFace_eq 1 (by decide) c hc]

/-- `decode` is the same function of the mask for every `N ≥ 1`. -/
theorem decode_indep (N : Nat) (hN : 1≤N) (e : List Bool) : decode N e=decode 1 e := by
  have hb : bitEdge N e=bitEdge 1 e := funext (fun d => by rw [bitEdge_eq, bitEdge_eq])
  have hs : selEdges N e=selEdges 1 e := funext (selEdges_eq N e)
  have hlr : ∀ (ll : List Nat) (r : Nat), (List.range 6).filter (fun a => labAt ll (lowerRim N a)==r)=
      (List.range 6).filter (fun a => labAt ll (lowerRim 1 a)==r) := fun ll r =>
    List.filter_congr (fun a ha => by rw [lowerRim_eq N a (List.mem_range.mp ha)])
  unfold decode
  rw [hb, hs, poFace_eq1 N hN 0 (by decide), poFace_eq1 N hN 1 (by decide), poFace_eq1 N hN 2 (by decide)]
  simp only [hlr]

theorem decode_length (N : Nat) (e : List Bool) (h : e.length≠2697) : decode N e=false := by
  unfold decode; simp [h]

theorem decode_take (e : List Bool) : decode 1 (e.take 2698)=decode 1 e := by
  by_cases h : e.length≤2698
  · rw [List.take_of_length_le h]
  · rw [decode_length 1 _ (by simp; omega), decode_length 1 _ (by omega)]

/-! ### The registered decoder bit -/

/-- Registered `decode`, on `pairWords x e`. -/
def decW (w : Word) : Word := dtree 2698 (fun u => [decode 1 u]) (secondWord w)

theorem decW_polyTime : PolyTime decW :=
  polyTime_comp (g:=dtree 2698 (fun u => [decode 1 u])) (dtree_polyTime _ _) secondWord_polyTime

theorem decW_spec (x e : Word) : decW (pairWords x e)=[decode 1 e] := by
  simp [decW, dtree_spec, decode_take]

/-! ### Test X2 (Python `assembly_views` and `assembly_nonoverlap`) -/

/-- Number of faces of the body with `N` sources. -/
def nFaces (N : Nat) : Nat := 2*N+1798

/-- Python `fixed`: the 1797 source-free faces and the restored source faces
`(2,0,A_0)`, `(1,2,A_0)`, `(0,1,A_{N-1})` (faces `0`, `1`, `2N` of `fullFaces N`). -/
def fixedL (N : Nat) : List Nat :=
  (List.range (nFaces N)).filter (fun i => i==0 || i==1 || i==2*N || decide (2*N+1≤i))

/-- The two faces of the always-retained hinge `X2 A_0 = (2, 285)`. -/
def hinge20 (N : Nat) : Nat × Nat :=
  ((incid (fullFaces N) (2,285)).getD 0 0, (incid (fullFaces N) (2,285)).getD 1 0)

/-- Python `retained`: the retained exterior labels (with both faces, ports included) and
`edge(2, first)`, as face pairs of `fullFaces N`, restricted to the fixed faces. -/
def retainedPairs (N : Nat) (e : List Bool) : List (Nat × Nat) :=
  (((List.range 2697).filter (fun x => bit e x)).map (extEnds N) ++ [hinge20 N]).filter
    (fun p => (fixedL N).contains p.1 && (fixedL N).contains p.2)

/-- A sorted label triple (Python `tuple(sorted(face))`). -/
def sortTri (t : Tri) : Tri :=
  let x := min t.1 (min t.2.1 t.2.2)
  let z := max t.1 (max t.2.1 t.2.2)
  (x, t.1+t.2.1+t.2.2-x-z, z)

def lexLe3 (a b : Tri) : Bool :=
  decide (a.1<b.1) || (a.1==b.1 && (decide (a.2.1<b.2.1) || (a.2.1==b.2.1 && decide (a.2.2≤b.2.2))))

/-- The serializer's face order: sorted triples, sorted lexicographically. -/
def sortedFaces (N : Nat) : List Tri := ((fullFaces N).map sortTri).mergeSort lexLe3

/-- Python `face_order_map`: actual index of reference face `f`. -/
def actIdx (N f : Nat) : Nat := (sortedFaces N).idxOf (sortTri ((fullFaces N).getD f (0,0,0)))

/-- The actual faces of an assembly, in increasing order (Python `actual_faces`). -/
def viewFaces (N : Nat) (part : List Nat) : List Nat := (part.map (actIdx N)).mergeSort (fun a b => decide (a≤b))

def edgeIn (A : List Nat) (E : MaskAdapter.Edge) : Bool := A.contains E.face0 && A.contains E.face1

/-- Python `e in retained` for the body edge between two actual faces. -/
def isRetained (N : Nat) (ps : List (Nat × Nat)) (E : MaskAdapter.Edge) : Bool :=
  ps.any (fun q => (actIdx N q.1==E.face0 && actIdx N q.2==E.face1) ||
    (actIdx N q.1==E.face1 && actIdx N q.2==E.face0))

/-- Python `assembly_views`: the open view mesh of one assembly and its mask. -/
def viewMesh (m : MaskAdapter.Mesh) (N : Nat) (ps : List (Nat × Nat)) (part : List Nat) :
    MaskAdapter.Mesh × List Bool :=
  let A := viewFaces N part
  let es := m.edges.filter (edgeIn A)
  (⟨A.map (MaskAdapter.faceAt m),
    es.map (fun E => { E with face0 := A.idxOf E.face0, face1 := A.idxOf E.face1 })⟩,
   es.map (isRetained N ps))

/-- **Test X2** (Interface type `x2 (m : MaskAdapter.Mesh) (N : Nat) (e : W) : Bool`). -/
def x2 (m : MaskAdapter.Mesh) (N : Nat) (e : W) : Bool :=
  let ps := retainedPairs N e
  match ufTreeParts (nFaces N) (fixedL N) ps with
  | none => false
  | some parts =>
    parts.length==2 &&
    -- boundary faces at the right ports (Python `fixed_face_forest` checks)
    partIdx parts 0==partIdx parts 1 && partIdx parts (2*N)==partIdx parts (portOuter N 0) &&
    partIdx parts 0!=partIdx parts (2*N) &&
    parts.all (fun part => MaskAdapter.check (viewMesh m N ps part).1 (viewMesh m N ps part).2)

/-! ### `acc` and `extWOf`, with X1 as a parameter -/

/-- Interface `acc`, with the cross-assembly test `x1` as an explicit parameter. -/
def accP (x1 : W → W → Bool) (bodyW : W → W) (x e : W) : Bool :=
  x1 x e && (match BinaryTarget.parseMesh (bodyW x) with | some m => x2 m (srcN x) e | none => false)

/-- Interface `extWOf`, from registered programs `x1W` (on `pairWords x e`) and `x2W`
(on `pairWords x (pairWords bits e)`). -/
def extWOfP (x1W x2W : W → W) (bodyW : W → W) : W → W :=
  RegisteredBooleanWords.combine (fun a b => a && b) decW
    (RegisteredBooleanWords.combine (fun a b => a && b) x1W
      (fun w => x2W (pairWords (firstWord w) (pairWords (bodyW (firstWord w)) (secondWord w)))))

theorem extWOfP_polyTime (x1W x2W bodyW : W → W) (h1 : PolyTime x1W) (h2 : PolyTime x2W)
    (hb : PolyTime bodyW) : PolyTime (extWOfP x1W x2W bodyW) :=
  RegisteredBooleanWords.combine_polyTime _ _ _ decW_polyTime
    (RegisteredBooleanWords.combine_polyTime _ _ _ h1
      (polyTime_comp (g:=x2W) h2 (pairWith_polyTime _ _ firstWord_polyTime
        (pairWith_polyTime _ _ (polyTime_comp (g:=bodyW) hb firstWord_polyTime) secondWord_polyTime))))

theorem extAccOf_extWOfP (x1W x2W bodyW : W → W) (x e : W) :
    ConvexUnfolding.SectionH.Reduction.Geometry.extAccOf (extWOfP x1W x2W bodyW) x e=
      (decode 1 e && (x1W (pairWords x e)).headD false &&
        (x2W (pairWords x (pairWords (bodyW x) e))).headD false) := by
  simp [ConvexUnfolding.SectionH.Reduction.Geometry.extAccOf, extWOfP,
    RegisteredBooleanWords.combine_spec, decW_spec, Bool.and_assoc]

/-- Interface `extWOf_meaning`, conditional on the meaning of the two parameter programs. -/
theorem extWOfP_meaning (x1 : W → W → Bool) (x1W x2W bodyW : W → W)
    (h1 : ∀ x e, (x1W (pairWords x e)).headD false=x1 x e)
    (h2 : ∀ x bits e, (x2W (pairWords x (pairWords bits e))).headD false=
      (match BinaryTarget.parseMesh bits with | some m => x2 m (srcN x) e | none => false)) :
    ∀ x src e, BinarySource.parse x=some src →
      ConvexUnfolding.SectionH.Reduction.Geometry.extAccOf (extWOfP x1W x2W bodyW) x e=
        (decode (srcN x) e && accP x1 bodyW x e) := by
  intro x src e hp
  have hN : 1≤srcN x := by
    rw [srcN_of_parse hp]; exact ConvexUnfolding.SectionH.CountingExterior.ExteriorCount.nSrc_pos x src hp
  rw [extAccOf_extWOfP, decode_indep _ hN, h1, h2]
  simp [accP, Bool.and_assoc]

/-- Interface `extWOf_decodes`: holds for all parameter programs. -/
theorem extWOfP_decodes (x1W x2W bodyW : W → W) :
    ConvexUnfolding.SectionI.Interface.ExtDecodes (extWOfP x1W x2W bodyW) := by
  intro x src hp e h
  have hN : 1≤srcN x := by
    rw [srcN_of_parse hp]; exact ConvexUnfolding.SectionH.CountingExterior.ExteriorCount.nSrc_pos x src hp
  rw [extAccOf_extWOfP] at h
  simp only [Bool.and_eq_true] at h
  rw [decode_indep _ hN]; exact h.1.1

end ConvexUnfolding.SectionI.Ext
