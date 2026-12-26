import FlatScan
import MeshRead

namespace NetSpace
open Bloom.Search.Binary.Gen Bloom.Search.Binary.Turn
open ConvexUnfolding.SectionI.Reg (rep)
open SingleCut Complexity Mesh
set_option maxHeartbeats 1000000

variable {n e : Nat}

def incident (d : Data n e) (v : Nat) (i : Fin e) := decide (d.u i = v ∨ d.v i = v)

def sole (d : Data n e) (a : Masks.Mask e) (v : Nat) (i : Fin e) :=
  ∀ j, (incident d v j = true ∧ a j = true) ↔ j = i

def pivotAt (cap : Bool) (d : Data n e) (a b : Masks.Mask e) (v : Nat) : Prop :=
  (cap = true → picks (incident d v) ≤ 5) ∧
  ∃ i j, i ≠ j ∧ sole d a v i ∧ sole d b v j

def pivot (cap : Bool) (d : Data n e) (a b : Masks.Mask e) :=
  ∃ v, pivotAt cap d a b v

def atVertex (cap : Bool) (d : Data n e) (a b : Masks.Mask e) (v : Nat) : Bool :=
  (!cap || decide (picks (incident d v) ≤ 5)) &&
  decide (picks (fun i => incident d v i && a i) = 1) &&
  decide (picks (fun i => incident d v i && b i) = 1) &&
  decide (picks (fun i => incident d v i && a i && b i) = 0)

theorem atVertex_iff (cap : Bool) (d : Data n e) (a b : Masks.Mask e) (v : Nat) :
    atVertex cap d a b v = true ↔ pivotAt cap d a b v := by
  have zero : picks (fun i => incident d v i && a i && b i) = 0 ↔
      ∀ i, incident d v i = true → a i = true → b i = true → False := by
    simp only [picks,List.length_eq_zero_iff,List.eq_nil_iff_forall_not_mem,
      List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true]
    exact ⟨fun h i z c f => h i ⟨⟨z,c⟩,f⟩,fun h i u => h i u.1.1 u.1.2 u.2⟩
  have restrict : (!cap || decide (picks (incident d v) ≤ 5)) = true ↔
      (cap = true → picks (incident d v) ≤ 5) := by cases cap <;> simp
  simp only [atVertex,Bool.and_eq_true,restrict,decide_eq_true_eq,one_pick,
    zero,pivotAt,sole]
  constructor
  · rintro ⟨⟨⟨s,⟨i,h⟩⟩,⟨j,k⟩⟩,z⟩
    refine ⟨s,i,j,?_,h,k⟩
    rintro rfl
    exact z i ((h i).mpr rfl).1 ((h i).mpr rfl).2 ((k i).mpr rfl).2
  · rintro ⟨s,i,j,ne,h,k⟩
    exact ⟨⟨⟨s,⟨i,h⟩⟩,⟨j,k⟩⟩,fun t m x y =>
      ne (((h t).mp ⟨m,x⟩).symm.trans ((k t).mp ⟨m,y⟩))⟩

variable {X : Type} {w : X → Word} {N E : X → Nat}
    {d : ∀ x, Data (N x) (E x)} {a b : ∀ x, Masks.Mask (E x)} {v : X → Nat}

theorem incidence_fast (h : Fast w (fun x => (d x).word)) (u : Len w v)
    {i : ∀ x, Fin (E x)} (j : Idx w i) : Bit w (fun x => incident (d x) (v x) (i x)) := by
  have t := joinB (· || ·) (eqNat (u_time h i j) u) (eqNat (v_time h i j) u)
  exact t.change fun x => by simp [incident]

theorem atVertex_fast (cap : Bool) (h : Fast w (fun x => (d x).word))
    (ha : Mask w a) (hb : Mask w b) (u : Len w v) :
    Bit w (fun x => atVertex cap (d x) (a x) (b x) (v x)) := by
  have len := e_time h
  have inc := incidence_fast (d:=fun x : Mark E => d x.1)
    (i:=fun x => x.2) (h.lift E) (u.lift E) (idx w E)
  have A := Mask.test (s:=fun x : Mark E => a x.1) (ha.lift E) (idx w E)
  have B := Mask.test (s:=fun x : Mark E => b x.1) (hb.lift E) (idx w E)
  have deg := picks_fast len (p:=fun x i => incident (d x) (v x) i) inc
  have small : Bit w (fun x => decide (picks (incident (d x) (v x)) ≤ 5)) := by
    refine ((deg.drop (Len.const 5)).eq (Fast.const [])).change fun x => ?_
    simp [rep,← List.length_eq_zero_iff]
    exact Nat.sub_eq_zero_iff_le
  have l := picks_fast len (p:=fun x i => incident (d x) (v x) i && a x i)
    (joinB (· && ·) inc A)
  have r := picks_fast len (p:=fun x i => incident (d x) (v x) i && b x i)
    (joinB (· && ·) inc B)
  have no := picks_fast len (p:=fun x i => incident (d x) (v x) i && a x i && b x i)
    (joinB (· && ·) (joinB (· && ·) inc A) B)
  exact joinB (· && ·) (joinB (· && ·)
    (joinB (· && ·) (joinB (· || ·) (Bit.const (!cap)) small) (eqNat l (Len.const 1)))
    (eqNat r (Len.const 1))) (eqNat no (Len.const 0))

theorem pivot_space (cap : Bool) (h : Fast w (fun x => (d x).word))
    (ha : Mask w a) (hb : Mask w b) :
    Can w (fun x => pivot cap (d x) (a x) (b x)) := by
  have len := e_time h
  have l := any_fast len (p:=fun x i => atVertex cap (d x) (a x) (b x) ((d x).u i))
    (atVertex_fast (d:=fun x : Mark E => d x.1) (a:=fun x => a x.1) (b:=fun x => b x.1)
       cap (h.lift E) (ha.lift E) (hb.lift E)
      (u_time (a:=fun x : Mark E => d x.1) (h.lift E) (fun x => x.2) (idx w E)))
  have r := any_fast len (p:=fun x i => atVertex cap (d x) (a x) (b x) ((d x).v i))
    (atVertex_fast (d:=fun x : Mark E => d x.1) (a:=fun x => a x.1) (b:=fun x => b x.1)
       cap (h.lift E) (ha.lift E) (hb.lift E)
      (v_time (a:=fun x : Mark E => d x.1) (h.lift E) (fun x => x.2) (idx w E)))
  refine (l.or r).change fun x => ?_
  simp only [atVertex_iff]
  constructor
  · rintro (⟨i,h⟩|⟨i,h⟩) <;> exact ⟨_,h⟩
  rintro ⟨z,h⟩
  obtain ⟨i,j,_,p,_⟩ := h.2
  have y := ((p i).mpr rfl).1
  simp only [incident,decide_eq_true_eq] at y
  rcases y with f|f
  · exact .inl ⟨i,by rw [f]; exact h⟩
  · exact .inr ⟨i,by rw [f]; exact h⟩

end NetSpace
