module

public import ConvexUnfolding.Polyhedron.Source.DirectedSourceCorners

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Directed source edges have a unique matching face in the complete list.
Thus first-match lookup and the original last-write dictionary lookup agree. -/

@[expose] public section
namespace ConvexUnfolding.SectionD.UniqueDirectedNeighbors
open ConvexUnfolding.SectionC
open HistoryPlan KeyedInterpreter SourceFanGeometry SourceIncidence DirectedSourceCorners

theorem filter_incident (fs : List Labels) (z v : Nat) :
    (incident fs z).filter (directedEdge z v)=fs.filter (directedEdge z v) := by
  unfold incident
  rw [List.filter_filter]
  congr 1
  funext f
  cases he : directedEdge z v f with
  | false => simp
  | true => simp [edge_incident z v f he]

def UniqueDirected (fs : List Labels) (z : Nat) : Prop :=
  ∀v, (fs.filter (directedEdge z v)).length≤1

theorem currentStar_unique (previous z n : Nat) (hp : 2≤previous) (hz : previous<z) :
    UniqueDirected (currentStar previous z n) z := by
  have hp0 : previous≠0 := by omega
  have hp1 : previous≠1 := by omega
  have hz0 : z≠0 := by omega
  have hz1 : z≠1 := by omega
  have hzp : z≠previous := by omega
  have hnp : z+1≠previous := by omega
  have hn0 : z+1≠0 := by omega
  have hn1 : z+1≠1 := by omega
  have hnz : z+1≠z := by omega
  intro v
  by_cases hv0 : v=0
  · subst v
    cases n <;> simp [currentStar,directedEdge,hp0,hp1,hz0,hz1,hzp,hnp,hn0,hn1,hnz,
      Ne.symm hp0,Ne.symm hp1,Ne.symm hz0,Ne.symm hz1,Ne.symm hzp,Ne.symm hnp]
  by_cases hv1 : v=1
  · subst v
    cases n <;> simp [currentStar,directedEdge,hp0,hp1,hz0,hz1,hzp,hnp,hn0,hn1,hnz,
      Ne.symm hp0,Ne.symm hp1,Ne.symm hz0,Ne.symm hz1,Ne.symm hzp,Ne.symm hnp]
  by_cases hvp : v=previous
  · subst v
    cases n <;> simp [currentStar,directedEdge,hp0,hp1,hz0,hz1,hzp,hnp,hn0,hn1,hnz,
      Ne.symm hp0,Ne.symm hp1,Ne.symm hz0,Ne.symm hz1,Ne.symm hzp,Ne.symm hnp]
  by_cases hvn : v=z+1
  · subst v
    cases n <;> simp [currentStar,directedEdge,hp0,hp1,hz0,hz1,hzp,hnp,hn0,hn1,hnz,
      Ne.symm hp0,Ne.symm hp1,Ne.symm hz0,Ne.symm hz1,Ne.symm hzp,Ne.symm hnp]
  cases n <;> simp [currentStar,directedEdge,hv0,hv1,hvp,hvn,hz0,hz1,hzp]

theorem full_unique (fs : List Labels) (previous z n : Nat)
    (hp : 2≤previous) (hz : previous<z) (hi : incident fs z=currentStar previous z n) :
    UniqueDirected fs z := by
  intro v
  rw [←filter_incident fs z v,hi]
  exact currentStar_unique previous z n hp hz v

theorem stars_unique (fs : List Labels) (previous next n : Nat)
    (hp : 2≤previous) (hn : previous<next)
    (hi : ∀s, s∈stars previous next n → incident fs s.1=s.2) :
    ∀s, s∈stars previous next n → UniqueDirected fs s.1 := by
  induction n generalizing previous next with
  | zero => intro s hs; simp [stars] at hs
  | succ n ih =>
    intro s hs
    rcases List.mem_cons.mp hs with he|ht
    · subst s
      exact full_unique fs previous next n hp hn
        (hi (next,currentStar previous next n) List.mem_cons_self)
    · exact ih next (next+1) (by omega) (by omega)
        (fun t ht => hi t (List.mem_cons_of_mem _ ht)) s ht

theorem find_reverse_of_unique {α : Type u} (fs : List α) (p : α→Bool)
    (h : (fs.filter p).length≤1) : fs.reverse.find? p=fs.find? p := by
  rw [←List.getLast?_filter,←List.head?_filter]
  generalize he : fs.filter p=xs at *
  cases xs with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b tail => simp at h

theorem across_reverse (fs : List Labels) (z : Nat) (hu : UniqueDirected fs z) (f : Labels) :
    across fs.reverse z f=across fs z f := by
  unfold across
  cases preceding z f with
  | none => rfl
  | some p => exact find_reverse_of_unique fs (directedEdge z p) (hu p)

theorem sumRows_reverse (fs : List Labels) (z : Nat) (hu : UniqueDirected fs z)
    (gradient : Labels→Gradient) (rows : List Labels) :
    sumRows fs.reverse z gradient rows=sumRows fs z gradient rows := by
  induction rows with
  | nil => rfl
  | cons f rest ih => simp only [sumRows,across_reverse fs z hu f,ih]

/-- The inherited Python dictionary overwrites earlier equal edge keys.
Reverse lookup reifies that last-write rule while preserving face-scan order. -/
def lastWriteCurvature (fs : List Labels) (z : Nat) (gradient : Labels→Gradient) : Option Rat :=
  sumRows fs.reverse z gradient (incident fs z)

theorem lastWriteCurvature_eq (fs : List Labels) (z : Nat) (hu : UniqueDirected fs z)
    (gradient : Labels→Gradient) : lastWriteCurvature fs z gradient=curvature fs z gradient :=
  sumRows_reverse fs z hu gradient (incident fs z)

end ConvexUnfolding.SectionD.UniqueDirectedNeighbors
