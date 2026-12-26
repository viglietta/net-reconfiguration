module

public import ConvexUnfolding.Nets.Canonical.Geo
public import ConvexUnfolding.Development.MaskTreeBridge
public import ConvexUnfolding.Development.MaskAdapterCorrectness
public import ConvexUnfolding.Input.BinaryTargetValidation
public import ConvexUnfolding.Nets.Fibers.LabelGluing
public import ConvexUnfolding.Nets.Fibers.AllMaskCount
public import ConvexUnfolding.Nets.Exterior.ExteriorCount

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `hCheck`: the route half of `MaskAdapter.check` is `FullTree`

Proved here (no hypothesis beyond those displayed):

* `checkRoute_iff_fullTree`: for a valid mesh (`MeshValid`) whose labelled dual graph
  realises a `Layout` up to a renumbering of faces (`RealisesLayout`, defined below), the
  route half `checkRoute m mask (traversal m mask)` of `MaskAdapter.check` holds iff
  `FullTree` holds for the exterior and source parts of the mask;
* `check_spec_of`: `Interface.CheckSpec mesh (geoOf mesh)` for every mesh family that
  passes `checkMesh` and realises `layoutOf x` on every valid word;
* `check_spec_body`: the same for `mesh = meshOf ∘ bodyData`, from `Interface.TheoremVSpec`
  (which gives `checkMesh` through the unchanged `meshFromData_valid`) and `RealisesLayout`.

It is a hypothesis of
`check_spec_of` and `check_spec_body`, nothing else is.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.SectionH.CountingExterior

/-! ### 1. Counting retained labels under a label partition -/

theorem nodup_ofFn_inj : ∀ {n : Nat} (f : Fin n → Nat), (∀ i j, f i=f j → i=j) → (List.ofFn f).Nodup
  | 0, _, _ => by simp
  | n+1, f, h => by
    rw [List.ofFn_succ, List.nodup_cons]
    refine ⟨?_, nodup_ofFn_inj _ (fun i j e => Fin.succ_inj.mp (h _ _ e))⟩
    rw [List.mem_ofFn]
    rintro ⟨i, hi⟩
    exact Fin.succ_ne_zero i (h _ _ hi)

theorem ofFn_bit (m : List Bool) : List.ofFn (fun p : Fin m.length => bit m p.val)=m := by
  apply list_ext_bit (by simp)
  intro i hi
  have hi' : i<m.length := by simpa using hi
  rw [bit_ofFn _ i hi']

section CountSplit
variable {nE nX nS : Nat} {extPos srcPos : Nat → Nat} {posLabel : Nat → Sum Nat Nat}

theorem extPos_inj (hL : LabelPartition nE nX nS extPos srcPos posLabel) (x y : Fin nX)
    (h : extPos x.val=extPos y.val) : x=y := by
  have h1 := (hL.1 x.val x.isLt).2
  have h2 := (hL.1 y.val y.isLt).2
  rw [h, h2] at h1
  exact Fin.ext (Sum.inl.inj h1).symm

theorem srcPos_inj (hL : LabelPartition nE nX nS extPos srcPos posLabel) (x y : Fin nS)
    (h : srcPos x.val=srcPos y.val) : x=y := by
  have h1 := (hL.2.1 x.val x.isLt).2
  have h2 := (hL.2.1 y.val y.isLt).2
  rw [h, h2] at h1
  exact Fin.ext (Sum.inr.inj h1).symm

/-- **Count split.** Under a label partition, `|m| = |ext m| + |src m|` (retained labels). -/
theorem count_split (hL : LabelPartition nE nX nS extPos srcPos posLabel) (m : List Bool)
    (hm : m.length=nE) :
    m.count true=(extPart nX extPos m).count true+(srcPart nS srcPos m).count true := by
  have hperm : (List.ofFn (fun x : Fin nX => extPos x.val) ++
      List.ofFn (fun j : Fin nS => srcPos j.val)).Perm (List.ofFn (fun p : Fin m.length => p.val)) := by
    rw [List.perm_ext_iff_of_nodup]
    · intro a
      simp only [List.mem_append, List.mem_ofFn]
      constructor
      · rintro (⟨x, rfl⟩|⟨j, rfl⟩)
        · exact ⟨⟨extPos x.val, by rw [hm]; exact (hL.1 x.val x.isLt).1⟩, rfl⟩
        · exact ⟨⟨srcPos j.val, by rw [hm]; exact (hL.2.1 j.val j.isLt).1⟩, rfl⟩
      · rintro ⟨p, rfl⟩
        have h3 := hL.2.2 p.val (by rw [←hm]; exact p.isLt)
        split at h3
        · exact Or.inl ⟨⟨_, h3.1⟩, h3.2⟩
        · exact Or.inr ⟨⟨_, h3.1⟩, h3.2⟩
    · rw [List.nodup_append]
      refine ⟨nodup_ofFn_inj _ (extPos_inj hL), nodup_ofFn_inj _ (srcPos_inj hL), ?_⟩
      intro a ha b hb hab
      rw [List.mem_ofFn] at ha hb
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨j, rfl⟩ := hb
      have h1 := (hL.1 x.val x.isLt).2
      have h2 := (hL.2.1 j.val j.isLt).2
      rw [hab, h2] at h1
      cases h1
    · exact nodup_ofFn_inj _ (fun i j e => Fin.ext e)
  have e1 : extPart nX extPos m ++ srcPart nS srcPos m=
      (List.ofFn (fun x : Fin nX => extPos x.val) ++
        List.ofFn (fun j : Fin nS => srcPos j.val)).map (bit m) := by
    rw [List.map_append, List.map_ofFn, List.map_ofFn]
    rfl
  have e0 : m=(List.ofFn (fun p : Fin m.length => p.val)).map (bit m) := by
    rw [List.map_ofFn]
    exact (ofFn_bit m).symm
  rw [←List.count_append, e1]
  conv => lhs; rw [e0]
  exact ((hperm.map (bit m)).count_eq true).symm

end CountSplit

/-! ### 2. Realisation of a layout by a labelled mesh -/

/-- The labelled dual graph of the mesh `msh` realises the layout `L` with `N` sources, up to a
renumbering `π` of the faces with inverse `ρ`: the mesh has `2N+1+nQ` faces and `nE` labels;
the label at the position of exterior label `x` joins the faces `extEnds x`, and the label at
the position of source label `3i+k` joins the faces `patchEnds N i k` of the source patch. -/
def RealisesLayout (msh : MaskAdapter.Mesh) (N : Nat) (L : Layout) : Prop :=
  msh.faces.length=2*N+1+L.nQ ∧ msh.edges.length=L.nE ∧
  ∃π ρ : Nat → Nat,
    (∀f, f<msh.faces.length → π f<msh.faces.length ∧ ρ (π f)=f) ∧
    (∀g, g<msh.faces.length → ρ g<msh.faces.length ∧ π (ρ g)=g) ∧
    (∀x, x<L.nX → Joins (L.extEnds x) (π (MaskAdapter.edgeAt msh (L.extPos x)).face0)
        (π (MaskAdapter.edgeAt msh (L.extPos x)).face1)) ∧
    (∀i k, i<N → k<3 → Joins (patchEnds N i k) (π (MaskAdapter.edgeAt msh (L.srcPos (3*i+k))).face0)
        (π (MaskAdapter.edgeAt msh (L.srcPos (3*i+k))).face1))

theorem joins_same {p : Nat × Nat} {u v a b : Nat} (h1 : Joins p u v) (h2 : Joins p a b) :
    (u=a ∧ v=b) ∨ (u=b ∧ v=a) := by
  unfold Joins at h1 h2; omega

theorem joins_of_ends {p : Nat × Nat} {π : Nat → Nat} {a b u v : Nat} (h : Joins p (π a) (π b))
    (hj : (a=u ∧ b=v) ∨ (b=u ∧ a=v)) : Joins p (π u) (π v) := by
  rcases hj with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact h
  · exact joins_symm h

theorem fullAdj_symm (N nX : Nat) (extEnds : Nat → Nat × Nat) (e s : List Bool) :
    ∀u v, FullAdj N nX extEnds e s u v → FullAdj N nX extEnds e s v u := by
  rintro u v (⟨x, hx, hb, hj⟩|h)
  · exact Or.inl ⟨x, hx, hb, joins_symm hj⟩
  · exact Or.inr (gadj_symm N s u v h)

theorem adjacent_symm (msh : MaskAdapter.Mesh) (m : List Bool) :
    ∀u v, MaskAdapter.Adjacent msh m u v → MaskAdapter.Adjacent msh m v u := by
  rintro u v ⟨ei, he, hb, h|h⟩
  · exact ⟨ei, he, hb, Or.inr ⟨h.2, h.1⟩⟩
  · exact ⟨ei, he, hb, Or.inl ⟨h.2, h.1⟩⟩

section Realise
variable {msh : MaskAdapter.Mesh} {N : Nat} {L : Layout} {π ρ : Nat → Nat}

/-- A retained mesh edge maps to a retained hinge of the layout. -/
theorem adj_to_full (hL : LabelPartition L.nE L.nX (3*N) L.extPos L.srcPos L.posLabel)
    (hE : msh.edges.length=L.nE)
    (hx : ∀x, x<L.nX → Joins (L.extEnds x) (π (MaskAdapter.edgeAt msh (L.extPos x)).face0)
        (π (MaskAdapter.edgeAt msh (L.extPos x)).face1))
    (hs : ∀i k, i<N → k<3 → Joins (patchEnds N i k) (π (MaskAdapter.edgeAt msh (L.srcPos (3*i+k))).face0)
        (π (MaskAdapter.edgeAt msh (L.srcPos (3*i+k))).face1))
    (m : List Bool) (u v : Nat) (h : MaskAdapter.Adjacent msh m u v) :
    FullAdj N L.nX L.extEnds (extPart L.nX L.extPos m) (srcPart (3*N) L.srcPos m) (π u) (π v) := by
  obtain ⟨ei, hei, hb, hj⟩ := h
  have h3 := hL.2.2 ei (by rw [←hE]; exact hei)
  split at h3
  · next x _ =>
    obtain ⟨hxl, hxp⟩ := h3
    refine Or.inl ⟨x, hxl, ?_, ?_⟩
    · rw [extPart, bit_ofFn _ x hxl, hxp]; exact hb
    · have := hx x hxl
      rw [hxp] at this
      exact joins_of_ends this hj
  · next j _ =>
    obtain ⟨hjl, hjp⟩ := h3
    have hjd : j=3*(j/3)+j%3 := by omega
    refine Or.inr ⟨j/3, j%3, by omega, by omega, ?_, ?_⟩
    · rw [←hjd, srcPart, bit_ofFn _ j hjl, hjp]; exact hb
    · have := hs (j/3) (j%3) (by omega) (by omega)
      rw [←hjd, hjp] at this
      exact joins_of_ends this hj

/-- A retained hinge of the layout pulls back to a retained mesh edge. -/
theorem full_to_adj (hv : MaskAdapter.MeshValid msh)
    (hL : LabelPartition L.nE L.nX (3*N) L.extPos L.srcPos L.posLabel)
    (hE : msh.edges.length=L.nE)
    (hπ : ∀f, f<msh.faces.length → π f<msh.faces.length ∧ ρ (π f)=f)
    (hx : ∀x, x<L.nX → Joins (L.extEnds x) (π (MaskAdapter.edgeAt msh (L.extPos x)).face0)
        (π (MaskAdapter.edgeAt msh (L.extPos x)).face1))
    (hs : ∀i k, i<N → k<3 → Joins (patchEnds N i k) (π (MaskAdapter.edgeAt msh (L.srcPos (3*i+k))).face0)
        (π (MaskAdapter.edgeAt msh (L.srcPos (3*i+k))).face1))
    (m : List Bool) (u v : Nat)
    (h : FullAdj N L.nX L.extEnds (extPart L.nX L.extPos m) (srcPart (3*N) L.srcPos m) u v) :
    MaskAdapter.Adjacent msh m (ρ u) (ρ v) ∨ ρ u=ρ v := by
  -- the generic step: a retained label at position `ei` whose image joins `u v`
  have step : ∀ei p, ei<msh.edges.length → m.getD ei false=true →
      Joins p (π (MaskAdapter.edgeAt msh ei).face0) (π (MaskAdapter.edgeAt msh ei).face1) →
      Joins p u v → MaskAdapter.Adjacent msh m (ρ u) (ρ v) := by
    intro ei p hei hb h1 h2
    have hev := hv.2.2 ei hei
    have hf0 := hπ _ hev.1
    have hf1 := hπ _ hev.2.1
    rcases joins_same h2 h1 with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
    · rw [hf0.2, hf1.2]; exact ⟨ei, hei, hb, Or.inl ⟨rfl, rfl⟩⟩
    · rw [hf0.2, hf1.2]; exact ⟨ei, hei, hb, Or.inr ⟨rfl, rfl⟩⟩
  left
  rcases h with ⟨x, hxl, hb, hj⟩|⟨i, k, hi, hk, hb, hj⟩
  · have hp := (hL.1 x hxl).1
    rw [extPart, bit_ofFn _ x hxl] at hb
    exact step (L.extPos x) _ (by rw [hE]; exact hp) hb (hx x hxl) hj
  · have hjl : 3*i+k<3*N := by omega
    have hp := (hL.2.1 _ hjl).1
    rw [srcPart, bit_ofFn _ _ hjl] at hb
    exact step (L.srcPos (3*i+k)) _ (by rw [hE]; exact hp) hb (hs i k hi hk) hj

end Realise

/-- **Route half = `FullTree`.** For a valid mesh realising the layout `L` (with `N` sources and
a label partition of its `nE` labels), and a mask of the right length, the route half of
`MaskAdapter.check` holds iff the exterior and source parts form a dual spanning tree. -/
theorem checkRoute_iff_fullTree (msh : MaskAdapter.Mesh) (N : Nat) (L : Layout)
    (hv : MaskAdapter.MeshValid msh)
    (hL : LabelPartition L.nE L.nX (3*N) L.extPos L.srcPos L.posLabel)
    (hR : RealisesLayout msh N L) (m : List Bool) (hm : m.length=msh.edges.length) :
    MaskAdapter.checkRoute msh m (MaskAdapter.traversal msh m)=true ↔
      FullTree N L.nQ L.nX L.extEnds (extPart L.nX L.extPos m) (srcPart (3*N) L.srcPos m) := by
  obtain ⟨hF, hE, π, ρ, hπ, hρ, hx, hs⟩ := hR
  rw [MaskAdapter.checkRoute_iff_connected msh m hv]
  have hcnt := count_split hL m (by rw [hm, hE])
  have h0 : 0<msh.faces.length := hv.1
  constructor
  · rintro ⟨_, hc, hconn⟩
    refine ⟨by omega, fun f hf => ?_⟩
    have hf' : f<msh.faces.length := by omega
    have himg : ∀g, g<msh.faces.length → Reach (FullAdj N L.nX L.extEnds (extPart L.nX L.extPos m)
        (srcPart (3*N) L.srcPos m)) (π 0) g := by
      intro g hg
      have := reach_image π (fun u v h => Or.inl (adj_to_full hL hE hx hs m u v h))
        (hconn (ρ g) (hρ g hg).1)
      rwa [(hρ g hg).2] at this
    exact reach_trans (reach_symm (fullAdj_symm _ _ _ _ _) (himg 0 h0)) (himg f hf')
  · rintro ⟨hc, hconn⟩
    refine ⟨hm, by omega, fun f hf => ?_⟩
    have himg : ∀g, g<msh.faces.length → Reach (MaskAdapter.Adjacent msh m) (ρ 0) g := by
      intro g hg
      have := reach_image ρ (full_to_adj hv hL hE hπ hx hs m) (hconn (π g) (by have := (hπ g hg).1; omega))
      rwa [(hπ g hg).2] at this
    exact reach_trans (reach_symm (adjacent_symm msh m) (himg 0 h0)) (himg f hf)

/-! ### 3. `Interface.CheckSpec` -/

/-- **`hCheck` for any mesh family** that passes `checkMesh` and realises `layoutOf x` on every
valid word, with `geo := geoOf mesh`. -/
theorem check_spec_of (mesh : W → MaskAdapter.Mesh)
    (hv : ∀x src, BinarySource.parse x=some src → MaskAdapter.checkMesh (mesh x)=true)
    (hR : ∀x src, BinarySource.parse x=some src → RealisesLayout (mesh x) (srcN x) (layoutOf x)) :
    CheckSpec mesh (geoOf mesh) := by
  intro x src hp m hm
  have hvm := hv x src hp
  have hval : MaskAdapter.MeshValid (mesh x) := (MaskAdapter.checkMesh_correct _).mp hvm
  have en := srcN_of_parse hp
  have hL : LabelPartition (layoutOf x).nE (layoutOf x).nX (3*srcN x) (layoutOf x).extPos
      (layoutOf x).srcPos (layoutOf x).posLabel := ExteriorMesh.label_partition (srcN x)
  rw [check_iff_route_geo mesh x m hvm, checkRoute_iff_fullTree (mesh x) (srcN x) (layoutOf x) hval hL
    (hR x src hp) m hm]
  rw [en]
  rfl

/-- **`hCheck` for the body mesh** `meshOf ∘ bodyData`, from Theorem V and the layout realisation. -/
theorem check_spec_body (bodyData : W → BinaryTarget.Data) (hV : TheoremVSpec bodyData)
    (hR : ∀x src, BinarySource.parse x=some src →
      RealisesLayout (meshOf (bodyData x)) (srcN x) (layoutOf x)) :
    CheckSpec (fun x => meshOf (bodyData x)) (geoData bodyData) := by
  refine check_spec_of (fun x => meshOf (bodyData x)) ?_ hR
  intro x src hp
  have hs := (hV x src hp).2.1
  cases hmd : BinaryTarget.meshFromData (bodyData x) with
  | none => rw [hmd] at hs; simp at hs
  | some msh =>
    have : meshOf (bodyData x)=msh := by simp [meshOf, hmd]
    show MaskAdapter.checkMesh (meshOf (bodyData x))=true
    rw [this]
    exact (MaskAdapter.checkMesh_correct _).mpr (BinaryTarget.meshFromData_valid _ _ hmd)

end ConvexUnfolding.SectionI.CanB
