module

public import ConvexUnfolding.Nets.Tables.SaturationGuardLabels
public import ConvexUnfolding.Nets.Exterior.DecodePython
public import ConvexUnfolding.Nets.Guards.AcycGuard
public import ConvexUnfolding.Nets.Assembly.X1Hinge

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The H1 guard graph and the decoder guard graph

The former uses triples of vertex labels and full-mask retained hinges.
The latter uses exterior face indices and the extracted word. Both directions
below follow the literal exterior edge incidence.
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.Saturation

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode (Adj)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.ExteriorTest.DecodePython
open ConvexUnfolding.SectionI.ExteriorTest.PyBlueprintData
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.H1Cert

theorem pySel_edge_indices (e : List Bool) (ff : List Nat) (p : Nat × Nat) :
    p∈pySel e ff ↔ ∃ z, z<2697 ∧ bit e z=true ∧ isPortB (E0 z)=false ∧
      (I0 z).1∈ff ∧ (I0 z).2∈ff ∧ I0 z=p := by
  unfold pySel
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨z,hz,hp⟩
    split at hp
    next h =>
      simp only [Option.some.injEq] at hp
      simp only [Bool.and_eq_true,Bool.not_eq_true',List.contains_iff_mem] at h
      exact ⟨z,List.mem_range.mp hz,h.1.1.1,h.1.1.2,h.1.2,h.2,hp⟩
    next => cases hp
  · rintro ⟨z,hz,hb,hn,hf,hg,rfl⟩
    refine ⟨z,List.mem_range.mpr hz,?_⟩
    simp only [hb,hn,List.contains_iff_mem.mpr hf,List.contains_iff_mem.mpr hg,
      Bool.not_false,Bool.and_self,ite_true]

theorem guard_step_from_decoder (N : Nat) (m : List Bool) (j : Nat) (hj : j<13)
    (f g : Nat) (hadj : Adj (pySel (extPart 2697 (extPos N) m) (localGuard j)) f g) :
    Dual.Reach mem3 (KeptM N m) (· ∈ guardFaces N j) (externalFace N f) (externalFace N g) := by
  let ff := localGuard j
  let e := extPart 2697 (extPos N) m
  have hstep : ∀ a b, (a,b)∈pySel e ff →
      Dual.Reach mem3 (KeptM N m) (· ∈ guardFaces N j) (externalFace N a) (externalFace N b) := by
    intro a b h
    obtain ⟨z,hz,hb,hn,ha,hh,he⟩ := (pySel_edge_indices e ff (a,b)).mp h
    have ea := congrArg Prod.fst he
    have eb := congrArg Prod.snd he
    change (I0 z).1=a at ea
    change (I0 z).2=b at eb
    subst a; subst b
    by_cases ht : externalFace N (I0 z).1=externalFace N (I0 z).2
    · rw [ht]; exact .refl _
    obtain ⟨hPair,h0,h1,h2,h3⟩ := Ext.X1H.lab_edge N z hz hn
    have toMem : ∀ t v, v∈Ext.triList t → mem3 t v := by
      intro t v h
      simpa only [Ext.triList,List.mem_cons,List.not_mem_nil,or_false,mem3] using h
    have hkept : KeptM N m (Ext.X1H.lab N z).1 (Ext.X1H.lab N z).2 := by
      refine ⟨extPos N z,(Acyc.fullLabels_extPos N z hz).2,?_,?_⟩
      · rw [(Acyc.fullLabels_extPos N z hz).1,extEdges_getD N z hz]
        exact hPair
      · change bit (List.ofFn (fun i : Fin 2697 => bit m (extPos N i.val))) z=true at hb
        rw [bit_ofFn _ _ hz] at hb
        exact hb
    apply Dual.reach_single
    refine ⟨?_,?_,ht,_,_,Nat.ne_of_lt (Ext.X1H.lab_lt N z hz),toMem _ _ h0,toMem _ _ h1,
      toMem _ _ h2,toMem _ _ h3,hkept⟩
    · rw [guard_faces_as_indices N j hj]; exact List.mem_map.mpr ⟨_,ha,rfl⟩
    · rw [guard_faces_as_indices N j hj]; exact List.mem_map.mpr ⟨_,hh,rfl⟩
  rcases hadj with h|h
  · exact hstep f g h
  · exact Dual.reach_symm (hstep g f h)

theorem decoder_connected_implies_guard_connected (N : Nat) (m : List Bool) (j : Nat) (hj : j<13)
    (hconn : ∀ f ∈ localGuard j, ∀ g ∈ localGuard j,
      Reach (Adj (pySel (extPart 2697 (extPos N) m) (localGuard j))) f g) :
    GuardConnected N m j := by
  intro t u ht hu
  rw [guard_faces_as_indices N j hj] at ht hu
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
  have h := hconn f hf g hg
  clear ht hu hf hg
  induction h with
  | refl => exact .refl _
  | step h hfg ih => exact Dual.reach_trans ih (guard_step_from_decoder N m j hj _ _ hfg)

/-- This is the saturation input for every one of the thirteen literal face lists. -/
theorem disconnected_guard_pair (N : Nat) (m : List Bool)
    (hH : ∀ j, j<13 → ¬GuardConnected N m j) (ff : List Nat) (hf : ff∈pyGuardFaces) :
    ∃ a ∈ ff, ∃ b ∈ ff, ¬Reach (Adj (pySel (extPart 2697 (extPos N) m) ff)) a b := by
  classical
  obtain ⟨j,hj,hff⟩ := List.getElem_of_mem hf
  have h13 : j<13 := hj
  have he : ff=localGuard j := hff.symm.trans (getD_lt [] hj).symm
  rw [he]
  apply Classical.byContradiction
  intro h
  apply hH j h13
  apply decoder_connected_implies_guard_connected N m j h13
  intro a ha b hb
  exact Classical.byContradiction (fun hn => h ⟨a,ha,b,hb,hn⟩)

theorem decoder_step_from_guard (N : Nat) (hN : 1≤N) (m : List Bool) (j : Nat)
    (hj : j<13) (f g : Nat × Nat × Nat)
    (ha : Dual.Adj mem3 (KeptM N m) (· ∈ guardFaces N j) f g) :
    Adj (pySel (extPart 2697 (extPos N) m) (localGuard j))
      ((extFaces N).idxOf f) ((extFaces N).idxOf g) := by
  obtain ⟨hf,hg,hfg,u,v,huv,h1,h2,h3,h4,p,hp,hl,hb⟩ := ha
  obtain ⟨hfm,hfi⟩ := guard_face_index N j hj f hf
  obtain ⟨hgm,hgi⟩ := guard_face_index N j hj g hg
  obtain ⟨z,hz,hlab,hpl,hjoin⟩ := Acyc.common_edge N hfm hgm hfg huv h1 h2 h3 h4
  have hep : p=extPos N z := ((Fib.MC.fullLabels_nodup N).getD_inj hp hpl).1 (hl.trans hlab.symm)
  have hbit : bit (extPart 2697 (extPos N) m) z=true := by
    unfold extPart
    rw [bit_ofFn _ _ hz,← hep]
    exact hb
  have hn : isPortB (E0 z)=false := by
    apply nonport_of_ne N z hz
    intro c hc he
    rw [he,extEnds_port N c hN hc] at hjoin
    have hpf : portFace N c≤2*N := by unfold portFace; split <;> (try split) <;> omega
    unfold Acyc.lnum Joins at hjoin
    rcases hjoin with ⟨h,_⟩|⟨h,_⟩ <;> dsimp only at h <;> omega
  rw [extEnds_nonport N z hz hn] at hjoin
  unfold Acyc.lnum Joins at hjoin
  dsimp only at hjoin
  rcases hjoin with ⟨h,k⟩|⟨h,k⟩
  · have hf' := Nat.add_right_cancel h
    have hg' := Nat.add_right_cancel k
    exact Or.inl ((pySel_edge_indices _ _ _).mpr ⟨z,hz,hbit,hn,hf'.symm ▸ hfi,
      hg'.symm ▸ hgi,Prod.ext hf' hg'⟩)
  · have hg' := Nat.add_right_cancel h
    have hf' := Nat.add_right_cancel k
    exact Or.inr ((pySel_edge_indices _ _ _).mpr ⟨z,hz,hbit,hn,hg'.symm ▸ hgi,
      hf'.symm ▸ hfi,Prod.ext hg' hf'⟩)

theorem guard_connected_iff_decoder_connected (N : Nat) (hN : 1≤N) (m : List Bool)
    (j : Nat) (hj : j<13) :
    GuardConnected N m j ↔ ∀ f ∈ localGuard j, ∀ g ∈ localGuard j,
      Reach (Adj (pySel (extPart 2697 (extPos N) m) (localGuard j))) f g := by
  refine ⟨?_,decoder_connected_implies_guard_connected N m j hj⟩
  intro hc f hf g hg
  have hgface : ∀ i, i∈localGuard j → externalFace N i∈guardFaces N j := by
    intro i hi
    rw [guard_faces_as_indices N j hj]
    exact List.mem_map.mpr ⟨i,hi,rfl⟩
  have hh := hc _ _ (hgface f hf) (hgface g hg)
  have lift : ∀ t u, Dual.Reach mem3 (KeptM N m) (· ∈ guardFaces N j) t u →
      Reach (Adj (pySel (extPart 2697 (extPos N) m) (localGuard j)))
        ((extFaces N).idxOf t) ((extFaces N).idxOf u) := by
    intro t u hu
    induction hu with
    | refl => exact .refl
    | tail _ edge ih => exact .step ih (decoder_step_from_guard N hN m j hj _ _ edge)
  simpa only [external_face_index N f (localGuard_bound j hj f hf),
    external_face_index N g (localGuard_bound j hj g hg)] using lift _ _ hh

#print axioms disconnected_guard_pair
#print axioms guard_connected_iff_decoder_connected
end ConvexUnfolding.SectionK.Saturation
