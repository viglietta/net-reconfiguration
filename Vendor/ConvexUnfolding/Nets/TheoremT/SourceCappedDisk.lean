module

public import ConvexUnfolding.Nets.TheoremT.BoundaryHolonomy
public import ConvexUnfolding.Nets.Fibers.DiskSource

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The source disk closed by one formal cap

Source faces retain their inherited full-mesh indices. The extra face `2*N+1`
closes the three root edges. Root neighbor lists need no cyclic ordering:
their incoming and outgoing face sums agree by a finite telescoping identity.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase.Capped

open Lean.Grind ConvexUnfolding.SectionI.Fib
open Hol
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase

attribute [local simp] Rat.add_zero Rat.zero_add

def sources (N : Nat) : List Nat := (List.range N).map (285+·)
def vertices (N : Nat) : List Nat := 0::1::2::sources N
def src (N z : Nat) : Prop := 285≤z ∧ z<285+N

def capRest (N a b : Nat) : Nat :=
  if a=2 ∧ b=0 then 0 else if a=1 ∧ b=2 then 1 else 2*N+1
def lf (N : Nat) : Nat → Nat → Nat := DS.lfP N (capRest N)
def nb (N z : Nat) : List Nat :=
  if z=0 then 1::2::sources N else if z=1 then 0::2::sources N
  else if z=2 then [0,1,285] else DS.nbS N z

theorem sources_mem (N z : Nat) : z ∈ sources N ↔ src N z := by
  simp only [sources,List.mem_map,List.mem_range,src]
  constructor
  · rintro ⟨i,hi,rfl⟩; omega
  · intro h; exact ⟨z-285,by omega,by omega⟩

theorem vertices_mem (N z : Nat) : z ∈ vertices N ↔ z<3 ∨ src N z := by
  simp only [vertices,List.mem_cons,sources_mem,src]
  constructor <;> intro h <;> omega

theorem sources_nodup (N : Nat) : (sources N).Nodup := by
  exact List.Pairwise.map (285+·) (fun a b hab h => hab (by omega)) List.nodup_range

theorem vertices_nodup (N : Nat) : (vertices N).Nodup := by
  simp only [vertices,List.nodup_cons,List.mem_cons,sources_mem,src]
  exact ⟨by omega,by omega,by omega,sources_nodup N⟩

theorem nb_nodup (N z : Nat) (hz : z ∈ vertices N) : (nb N z).Nodup := by
  by_cases h0 : z=0
  · subst z; simp only [nb,ite_true,List.nodup_cons,List.mem_cons,sources_mem,src]
    exact ⟨by omega,by omega,sources_nodup N⟩
  by_cases h1 : z=1
  · subst z; change (0::2::sources N).Nodup
    simp only [List.nodup_cons,List.mem_cons,sources_mem,src]
    exact ⟨by omega,by omega,sources_nodup N⟩
  by_cases h2 : z=2
  · subst z; simp [nb]
  have hs : src N z := (vertices_mem N z).mp hz |>.resolve_left (by omega)
  have he : z=285+(z-285) := by unfold src at hs; omega
  simp only [nb,h0,h1,h2,ite_false]
  rw [he]
  exact DS.nbS_nodup N (z-285)

def Adj (N z w : Nat) : Prop :=
  (z<3 ∧ w<3 ∧ z≠w) ∨
  ((z=0 ∨ z=1) ∧ src N w) ∨ ((w=0 ∨ w=1) ∧ src N z) ∨
  (z=2 ∧ w=285) ∨ (z=285 ∧ w=2) ∨
  (src N z ∧ src N w ∧ (z+1=w ∨ w+1=z))

theorem adj_symm (N z w : Nat) : Adj N z w → Adj N w z := by
  unfold Adj src; intro h; omega

theorem nb_mem (N : Nat) (hN : 0<N) (z w : Nat) (hz : z ∈ vertices N) :
    w ∈ nb N z ↔ Adj N z w := by
  have hv := (vertices_mem N z).mp hz
  by_cases h0 : z=0
  · subst z
    change w ∈ 1::2::sources N ↔ _
    simp [List.mem_cons,sources_mem,Adj,src]
    omega
  by_cases h1 : z=1
  · subst z
    change w ∈ 0::2::sources N ↔ _
    simp [List.mem_cons,sources_mem,Adj,src]
    omega
  by_cases h2 : z=2
  · subst z
    change w ∈ [0,1,285] ↔ _
    simp [List.mem_cons,Adj,src]
    omega
  have hs : src N z := hv.resolve_left (by omega)
  simp only [nb,h0,h1,h2,ite_false,DS.nbS,DS.prevS]
  split <;> split <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,Adj,src] at * <;> omega

theorem nb_closed (N : Nat) (hN : 0<N) (z w : Nat)
    (hz : z ∈ vertices N) (hw : w ∈ nb N z) : w ∈ vertices N := by
  have h := (nb_mem N hN z w hz).mp hw
  apply (vertices_mem N w).mpr
  unfold Adj at h
  unfold src at h ⊢
  omega

theorem nb_symmetric (N : Nat) (hN : 0<N) (z w : Nat)
    (hz : z ∈ vertices N) (hw : w ∈ vertices N) (h : w ∈ nb N z) : z ∈ nb N w :=
  (nb_mem N hN w z hw).mpr (adj_symm N z w ((nb_mem N hN z w hz).mp h))

theorem outer_faces (N : Nat) :
    lf N 0 1=2*N ∧ lf N 1 0=2*N+1 ∧ lf N 1 2=1 ∧
    lf N 2 1=2*N+1 ∧ lf N 2 0=0 ∧ lf N 0 2=2*N+1 := by
  simp [lf,DS.lfP,capRest]

theorem lsum_map (l : List Nat) (f : Nat → Nat) (b : Nat → Rat) :
    lsum (l.map f) b=lsum l (fun i => b (f i)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,lsum_cons,ih]

theorem range_telescopes (N : Nat) (b : Nat → Rat) :
    b 0+lsum (List.range N) (fun i => b (i+1))=lsum (List.range N) b+b N := by
  induction N with
  | zero => simp [lsum]
  | succ N ih =>
    rw [List.range_succ,lsum_append,lsum_append]
    simp only [lsum_cons,lsum,Rat.add_zero]
    grind

theorem root_zero_balance (N : Nat) (hN : 0<N) : FaceBalance (lf N) 0 (nb N 0) := by
  intro b
  obtain ⟨h01,h10,h12,h21,h20,h02⟩ := outer_faces N
  simp only [nb,ite_true,lsum_cons,h10,h01,h20,h02,sources,lsum_map]
  have hf : ∀ i ∈ List.range N, lf N (285+i) 0=2*(i+1) := by
    intro i hi
    have hiN := List.mem_range.mp hi
    rw [lf,DS.sf3 N (capRest N) i hiN]
    split <;> omega
  have hg : ∀ i ∈ List.range N, lf N 0 (285+i)=2*i := by
    intro i hi; exact DS.sf1 N (capRest N) i (List.mem_range.mp hi)
  rw [lsum_congr _ _ _ (fun i hi => congrArg b (hf i hi)),
    lsum_congr _ _ _ (fun i hi => congrArg b (hg i hi))]
  have ht := range_telescopes N (fun i => b (2*i))
  simp only [Nat.mul_zero] at ht
  grind

theorem root_one_balance (N : Nat) (hN : 0<N) : FaceBalance (lf N) 1 (nb N 1) := by
  intro b
  obtain ⟨h01,h10,h12,h21,h20,h02⟩ := outer_faces N
  change lsum (0::2::sources N) (fun w => b (lf N w 1))=
    lsum (0::2::sources N) (fun w => b (lf N 1 w))
  simp only [lsum_cons,h01,h10,h21,h12,sources,lsum_map]
  let f : Nat → Rat := fun i => b (if i<N then 2*i+1 else 2*N)
  have hf : ∀ i ∈ List.range N, b (lf N (285+i) 1)=f i := by
    intro i hi
    rw [lf,DS.sf2 N (capRest N) i (List.mem_range.mp hi)]
    simp only [f,List.mem_range.mp hi,ite_true]
  have hg : ∀ i ∈ List.range N, b (lf N 1 (285+i))=f (i+1) := by
    intro i hi
    rw [lf,DS.sf4 N (capRest N) i (List.mem_range.mp hi)]
  rw [lsum_congr _ _ _ hf,lsum_congr _ _ _ hg]
  have ht := range_telescopes N f
  have hF0 : f 0=b 1 := by simp [f,hN]
  have hFN : f N=b (2*N) := by simp [f]
  rw [hF0,hFN] at ht
  grind

theorem root_two_balance (N : Nat) (hN : 0<N) : FaceBalance (lf N) 2 (nb N 2) := by
  intro b
  obtain ⟨h01,h10,h12,h21,h20,h02⟩ := outer_faces N
  have hA : lf N 285 2=0 ∧ lf N 2 285=1 := by
    have h5 := DS.sf5 N (capRest N) 0 hN
    have h6 := DS.sf6 N (capRest N) 0 hN
    simpa only [lf,Nat.add_zero,DS.prevS,ite_true,Nat.mul_zero,Nat.zero_add] using And.intro h5 h6
  change lsum [0,1,285] (fun w => b (lf N w 2))=lsum [0,1,285] (fun w => b (lf N 2 w))
  simp only [lsum_cons,lsum,h02,h20,h12,h21,hA.1,hA.2]
  grind

/-- Every star in the capped disk is balanced, uniformly in the number of sources. -/
theorem face_balance (N : Nat) (hN : 0<N) (z : Nat) (hz : z ∈ vertices N) :
    FaceBalance (lf N) z (nb N z) := by
  by_cases h0 : z=0
  · subst z; exact root_zero_balance N hN
  by_cases h1 : z=1
  · subst z; exact root_one_balance N hN
  by_cases h2 : z=2
  · subst z; exact root_two_balance N hN
  have hs : src N z := (vertices_mem N z).mp hz |>.resolve_left (by omega)
  have he : z=285+(z-285) := by unfold src at hs; omega
  simp only [nb,h0,h1,h2,ite_false]
  rw [he]
  exact faceBalance_of_cyclic _ _ _ (DS.cyc_src N (capRest N) (z-285) (by unfold src at hs; omega))

#print axioms vertices_nodup
#print axioms nb_symmetric
#print axioms face_balance
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase.Capped
