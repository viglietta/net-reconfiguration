module

public import ConvexUnfolding.Polyhedron.Source.SourceIncidence
public import ConvexUnfolding.Polyhedron.Source.SourceCurvatureCycle

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Literal directed-corner lookup and bounded traversal of source stars. Lookup
is over the complete supplied face list, not a supplied neighbor certificate. -/

@[expose] public section
namespace ConvexUnfolding.SectionD.DirectedSourceCorners
open Lean.Grind
open ConvexUnfolding.SectionC
open HistoryPlan KeyedInterpreter SourceFanGeometry SourceCurvatureCycle SourceIncidence

def directedEdge (a b : Nat) (f : Labels) : Bool :=
  decide ((a=f.1 ∧ b=f.2.1) ∨ (a=f.2.1 ∧ b=f.2.2) ∨ (a=f.2.2 ∧ b=f.1))

/-- The corner preceding the first occurrence of z, matching f.index(z)
and f[(i+2)%3] in the inherited curvature routine. -/
def preceding (z : Nat) (f : Labels) : Option Nat :=
  if z=f.1 then some f.2.2 else if z=f.2.1 then some f.1
  else if z=f.2.2 then some f.2.1 else none

def across (fs : List Labels) (z : Nat) (f : Labels) : Option Labels := do
  let p ← preceding z f
  fs.find? (directedEdge z p)

def walk (fs : List Labels) (z : Nat) : Nat → Labels → Option (List Labels)
  | 0,_ => some []
  | n+1,f => do
      let g ← across fs z f
      let tail ← walk fs z n g
      return f::tail

theorem edge_incident (z v : Nat) (f : Labels) (h : directedEdge z v f=true) : z∈corners f := by
  simp only [directedEdge,decide_eq_true_eq] at h
  simp only [corners,List.mem_cons,List.not_mem_nil,or_false]
  rcases h with h|h|h
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr h.1)

/-- Filtering incident faces does not change a directed edge lookup. -/
theorem find_incident (fs : List Labels) (z v : Nat) :
    (incident fs z).find? (directedEdge z v)=fs.find? (directedEdge z v) := by
  unfold incident
  rw [List.find?_filter]
  congr 1
  funext f
  cases he : directedEdge z v f with
  | false => simp
  | true => simp [edge_incident z v f he]

theorem across_incident (fs : List Labels) (z : Nat) (f : Labels) :
    across (incident fs z) z f=across fs z f := by
  unfold across
  cases preceding z f with
  | none => rfl
  | some p => exact find_incident fs z p

theorem interior_across (fs : List Labels) (previous z : Nat)
    (hp : 2≤previous) (hz : previous<z)
    (hi : incident fs z=[(previous,0,z),(1,previous,z),(z,0,z+1),(1,z,z+1)]) :
    across fs z (previous,0,z)=some (z,0,z+1) ∧
    across fs z (z,0,z+1)=some (1,z,z+1) ∧
    across fs z (1,z,z+1)=some (1,previous,z) ∧
    across fs z (1,previous,z)=some (previous,0,z) := by
  have hp0 : previous≠0 := by omega
  have hp1 : previous≠1 := by omega
  have hz0 : z≠0 := by omega
  have hz1 : z≠1 := by omega
  have hzp : z≠previous := by omega
  have hnp : z+1≠previous := by omega
  have hn0 : z+1≠0 := by omega
  have hn1 : z+1≠1 := by omega
  have hnz : z+1≠z := by omega
  have hlookup (f : Labels) : across fs z f =
      across [(previous,0,z),(1,previous,z),(z,0,z+1),(1,z,z+1)] z f := by
    exact (across_incident fs z f).symm.trans (congrArg (fun xs => across xs z f) hi)
  rw [hlookup (previous,0,z),hlookup (z,0,z+1),hlookup (1,z,z+1),hlookup (1,previous,z)]
  simp [across,preceding,directedEdge,List.find?,hz0,hz1,hzp,hnp,Ne.symm hp0,Ne.symm hp1]

theorem terminal_across (fs : List Labels) (previous z : Nat)
    (hp : 2≤previous) (hz : previous<z)
    (hi : incident fs z=[(previous,0,z),(1,previous,z),(0,1,z)]) :
    across fs z (previous,0,z)=some (0,1,z) ∧
    across fs z (0,1,z)=some (1,previous,z) ∧
    across fs z (1,previous,z)=some (previous,0,z) := by
  have hp0 : previous≠0 := by omega
  have hp1 : previous≠1 := by omega
  have hz0 : z≠0 := by omega
  have hz1 : z≠1 := by omega
  have hzp : z≠previous := by omega
  have hlookup (f : Labels) : across fs z f =
      across [(previous,0,z),(1,previous,z),(0,1,z)] z f := by
    exact (across_incident fs z f).symm.trans (congrArg (fun xs => across xs z f) hi)
  rw [hlookup (previous,0,z),hlookup (0,1,z),hlookup (1,previous,z)]
  simp [across,preceding,directedEdge,List.find?,hz0,hz1,hzp,Ne.symm hp0,Ne.symm hp1]

theorem interior_walk (fs : List Labels) (previous z : Nat)
    (hp : 2≤previous) (hz : previous<z)
    (hi : incident fs z=[(previous,0,z),(1,previous,z),(z,0,z+1),(1,z,z+1)]) :
    walk fs z 4 (previous,0,z)=
      some [(previous,0,z),(z,0,z+1),(1,z,z+1),(1,previous,z)] := by
  obtain ⟨h0,h1,h2,h3⟩ := interior_across fs previous z hp hz hi
  simp only [walk,h0,h1,h2,h3,Option.bind,Bind.bind,pure,Pure.pure]

theorem terminal_walk (fs : List Labels) (previous z : Nat)
    (hp : 2≤previous) (hz : previous<z)
    (hi : incident fs z=[(previous,0,z),(1,previous,z),(0,1,z)]) :
    walk fs z 3 (previous,0,z)=some [(previous,0,z),(0,1,z),(1,previous,z)] := by
  obtain ⟨h0,h1,h2⟩ := terminal_across fs previous z hp hz hi
  simp only [walk,h0,h1,h2,Option.bind,Bind.bind,pure,Pure.pure]

/-- Sum the original complete incident scan, using actual across-edge
lookups. The face-gradient function is separated from this combinatorial
interpreter so that actual dictionary reads can be substituted exactly. -/
def sumRows (fs : List Labels) (z : Nat) (gradient : Labels → Gradient) :
    List Labels → Option Rat
  | [] => some 0
  | f::rest => do
      let g ← across fs z f
      let tail ← sumRows fs z gradient rest
      return det2 (gradient f) (gradient g)/2+tail

def curvature (fs : List Labels) (z : Nat) (gradient : Labels → Gradient) : Option Rat :=
  sumRows fs z gradient (incident fs z)

theorem interior_curvature (fs : List Labels) (previous z : Nat)
    (hp : 2≤previous) (hz : previous<z)
    (hi : incident fs z=[(previous,0,z),(1,previous,z),(z,0,z+1),(1,z,z+1)])
    (gradient : Labels → Gradient) :
    curvature fs z gradient=some
      (det2 (gradient (previous,0,z)) (gradient (z,0,z+1))/2+
        det2 (gradient (z,0,z+1)) (gradient (1,z,z+1))/2+
        det2 (gradient (1,z,z+1)) (gradient (1,previous,z))/2+
        det2 (gradient (1,previous,z)) (gradient (previous,0,z))/2) := by
  obtain ⟨h0,h1,h2,h3⟩ := interior_across fs previous z hp hz hi
  simp only [curvature,hi,sumRows,h0,h1,h2,h3,Option.bind,Bind.bind,pure,Pure.pure]
  congr 1
  simp only [Rat.zero_add,Rat.add_assoc,Rat.add_left_comm,Rat.add_comm]

theorem terminal_curvature (fs : List Labels) (previous z : Nat)
    (hp : 2≤previous) (hz : previous<z)
    (hi : incident fs z=[(previous,0,z),(1,previous,z),(0,1,z)])
    (gradient : Labels → Gradient) :
    curvature fs z gradient=some
      (det2 (gradient (previous,0,z)) (gradient (0,1,z))/2+
        det2 (gradient (0,1,z)) (gradient (1,previous,z))/2+
        det2 (gradient (1,previous,z)) (gradient (previous,0,z))/2) := by
  obtain ⟨h0,h1,h2⟩ := terminal_across fs previous z hp hz hi
  simp only [curvature,hi,sumRows,h0,h1,h2,Option.bind,Bind.bind,pure,Pure.pure]
  congr 1
  simp only [Rat.zero_add,Rat.add_assoc,Rat.add_left_comm,Rat.add_comm]

end ConvexUnfolding.SectionD.DirectedSourceCorners
