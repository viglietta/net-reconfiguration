import Bridge.PivotWitness

namespace Bridge.Pivot
open SingleCut Complexity ConvexUnfolding Wire MaskAdapter
open BinaryTarget (Data meshFromData parseMesh parseMesh_edge_bound)
open TotalSpace
variable {m k : Nat} {bits : Word} {M : Mesh} {raw : Data}
    {x y : Masks.Mask m} (limit : Bool) (r : Rule)

abbrev PivotStep (bits : Word) (raw : Data) :=
  @Leaf.Step m (valid r bits) (Scan.eligible limit raw)

def language : Language := fun w => FilterSearch.answer (Scan.gate limit r) r w = true

theorem membership : TapeSpace.InPSPACE (language limit r) :=
  FilterSearch.membership _ _ (Scan.fast _ _)

private theorem spec (w : Word) :
    language limit r w ↔ Framed w ∧
      let a := Binary.cuts (Width (base w)) (fields w).2.1
      let b := Binary.cuts (Width (base w)) (fields w).2.2
      test r (base w) a = true ∧ test r (base w) b = true ∧
        Reach (fun s t => Scan.gate limit r (base w) s t = true) a b := by
  simp [language,FilterSearch.answer,Space.path_iff _ _ _ Masks.surjective,and_assoc]

private theorem base_at (parse : BinaryTarget.parse bits = some raw)
    (mesh : meshFromData raw = some M) : parseMesh bits = some M := by
  rw [parseMesh,parse]
  exact mesh

private theorem read_pad (le : m ≤ Width bits) (a : Masks.Mask m) (i : Fin m) :
    (hinges (pad (Width bits) a))[i.val]? = some (!(a i)) := by
  have h := hingeAt (pad (Width bits) a) (i.castLE le)
  simpa [pad] using h

open SingleCut.Masks in
private theorem exchange {a b : Mask m} {f : Mask m → Bool} {g : Mask k → Bool}
    (le : m ≤ k) (same : ∀ z, g (pad k z) = true ↔ f z = true) :
    Step g (pad k a) (pad k b) ↔ Step f a b := by
  constructor
  · rintro ⟨p,q,i,j,ai,bi,aj,bj,rest⟩
    have hi : i.val < m := by
      apply Classical.byContradiction
      intro h
      simp [pad,h] at bi
    have hj : j.val < m := by
      apply Classical.byContradiction
      intro h
      simp [pad,h] at aj
    refine ⟨(same _).mp p,(same _).mp q,⟨i.val,hi⟩,⟨j.val,hj⟩,?_,?_,?_,?_,?_⟩
    · simpa [pad,hi] using ai
    · simpa [pad,hi] using bi
    · simpa [pad,hj] using aj
    · simpa [pad,hj] using bj
    · intro u ni nj
      have eu := rest (u.castLE le)
        (fun e => ni (Fin.ext (congrArg (@Fin.val k) e)))
        (fun e => nj (Fin.ext (congrArg (@Fin.val k) e)))
      simpa [pad] using eu
  · rintro ⟨p,q,i,j,ai,bi,aj,bj,rest⟩
    refine ⟨(same _).mpr p,(same _).mpr q,i.castLE le,j.castLE le,?_,?_,?_,?_,?_⟩
    · simpa [pad] using ai
    · simpa [pad] using bi
    · simpa [pad] using aj
    · simpa [pad] using bj
    · intro u ni nj
      by_cases h : u.val < m
      · have eq := rest ⟨u.val,h⟩
          (fun e => ni (Fin.ext (congrArg (@Fin.val m) e)))
          (fun e => nj (Fin.ext (congrArg (@Fin.val m) e)))
        simpa [pad,h] using eq
      · simp [pad,h]

private theorem step (parse : BinaryTarget.parse bits = some raw)
    (mesh : meshFromData raw = some M) (size : m = M.edges.length) (a b : Masks.Mask m) :
    Scan.gate limit r bits (pad (Width bits) a) (pad (Width bits) b) = true ↔
      PivotStep limit r bits raw a b := by
  have parsed := base_at parse mesh
  have le : m ≤ Width bits := size.symm ▸ parseMesh_edge_bound _ _ parsed
  obtain ⟨ws,hw,labels⟩ := Emit.edgeWords_spec parse
  have len : ws.length = m := by
    rw [← List.length_map (f:=SectionG.EdgeLabelSort.edgeVal) (as:=ws),labels,size]
    exact (SectionI.PropW.BodyView.edges_length _ _ mesh).symm
  have check := Scan.find_spec labels len (read_pad le a) (read_pad le b) limit
  rw [Scan.gate, Bool.and_eq_true,Execution.gate_eq,Masks.edge_iff,
    exchange le (fun q => padded (r:=r) parsed size q),hw]
  simp only [Bool.not_eq_true',decide_eq_false_iff_not]
  exact and_congr Iff.rfl check

private theorem paths (parse : BinaryTarget.parse bits = some raw)
    (mesh : meshFromData raw = some M) (size : m = M.edges.length) (a b : Masks.Mask m) :
    Reach (fun s t => Scan.gate limit r bits s t = true)
      (pad (Width bits) a) (pad (Width bits) b) ↔
      Reach (PivotStep limit r bits raw) a b := by
  have parsed := base_at parse mesh
  have le : m ≤ Width bits := size.symm ▸ parseMesh_edge_bound _ _ parsed
  have project (s t : Masks.Mask (Width bits)) (h : Scan.gate limit r bits s t = true) :
      PivotStep limit r bits raw (trim le s) (trim le t) := by
    have old := (Bool.and_eq_true_iff.mp h).1
    rw [Execution.gate_eq,Masks.edge_iff] at old
    apply (step limit r parse mesh size _ _).mp
    rw [exact_mask parsed size le old.1,exact_mask parsed size le old.2.1]
    exact h
  constructor
  · intro walk
    simpa only [left] using Reach.lift (trim le) (fun e => .single (project _ _ e)) walk
  · exact Reach.lift (pad (Width bits)) (fun e => .single ((step limit r parse mesh size _ _).mpr e))

theorem on_mesh (parse : BinaryTarget.parse bits = some raw)
    (mesh : meshFromData raw = some M) (size : m = M.edges.length) (a b : Masks.Mask m) :
    language limit r (Binary.instanceWord bits a b) ↔
    Net Rat r bits a ∧ Net Rat r bits b ∧ Reach (PivotStep limit r bits raw) a b := by
  have parsed := base_at parse mesh
  rw [spec]
  have fieldsEq : fields (Binary.instanceWord bits a b) =
      (bits,Binary.endpoint bits a,Binary.endpoint bits b) := by
    simp only [fields,Binary.instanceWord,Binary.unpack_encode,Option.getD_some]
  have baseEq : base (Binary.instanceWord bits a b) = bits := congrArg Prod.fst fieldsEq
  have good : Framed (Binary.instanceWord bits a b) := by
    rw [Framed,fieldsEq,baseEq]
    simp [Binary.instanceWord,Binary.unpack_encode,Binary.endpoint]
  rw [and_iff_right good,baseEq,fieldsEq]
  simp only [Binary.endpoint,Binary.read,
    padded parsed size,net_iff Rat,paths limit r parse mesh size]

theorem exact (w : Word) :
    language limit r w ↔
      ∃ (bits : Word) (raw : Data) (M : Mesh) (a b : Masks.Mask M.edges.length),
        BinaryTarget.parse bits = some raw ∧ meshFromData raw = some M ∧
        w = Binary.instanceWord bits a b ∧
        Net Rat r bits a ∧ Net Rat r bits b ∧ Reach (PivotStep limit r bits raw) a b := by
  constructor
  · intro ok
    obtain ⟨fr,va,vb,_⟩ := (spec limit r w).mp ok
    obtain ⟨M,p,_⟩ := shape va
    have le := parseMesh_edge_bound _ _ p
    let a := Binary.cuts (Width (base w)) (fields w).2.1
    let b := Binary.cuts (Width (base w)) (fields w).2.2
    have eq : w = Binary.instanceWord (base w) (trim le a) (trim le b) := by
      rw [Binary.instanceWord,Binary.endpoint,Binary.endpoint,
        exact_mask p rfl le va,exact_mask p rfl le vb,
        Binary.write fr.2.1,Binary.write fr.2.2]
      have ev : Binary.unpack w = some (fields w) := by
        unfold fields
        cases e : Binary.unpack w with
        | none => simp [Framed,e] at fr
        | some => rfl
      exact Binary.exact_input ev
    unfold parseMesh at p
    cases read : BinaryTarget.parse (base w) with
    | none => simp [read] at p
    | some d =>
      rw [read] at p
      exact ⟨_,d,M,_,_,read,p,eq,(on_mesh limit r read p rfl _ _).mp (eq ▸ ok)⟩
  · rintro ⟨bits,d,M,a,b,read,h,rfl,yes⟩
    exact (on_mesh limit r read h rfl _ _).mpr yes

end Bridge.Pivot
