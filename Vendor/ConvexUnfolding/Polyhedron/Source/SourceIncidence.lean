module

public import ConvexUnfolding.Polyhedron.Source.SourceRows

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Complete incident-face lists for every source label, in actual emission order.
The later directed across-edge step determines the cyclic gradient order. -/

@[expose] public section
namespace ConvexUnfolding.SectionD.SourceIncidence
open ConvexUnfolding.SectionC
open HistoryPlan KeyedInterpreter SourceRows

def incident (fs : List Labels) (v : Nat) : List Labels :=
  fs.filter fun f => decide (v∈corners f)

theorem incident_cons (f : Labels) (fs : List Labels) (v : Nat) :
    incident (f::fs) v=if v∈corners f then f::incident fs v else incident fs v := by
  simp only [incident,List.filter_cons,decide_eq_true_eq]

theorem incident_append (fs gs : List Labels) (v : Nat) :
    incident (fs++gs) v=incident fs v++incident gs v := List.filter_append _ _

def currentStar (previous current remaining : Nat) : List Labels :=
  if remaining=0 then [(previous,0,current),(1,previous,current),(0,1,current)]
  else [(previous,0,current),(1,previous,current),(current,0,current+1),(1,current,current+1)]

def stars (previous next : Nat) : Nat → List (Nat × List Labels)
  | 0 => []
  | n+1 => (next,currentStar previous next n)::stars next (next+1) n

theorem labels_corner_bounds (previous next n : Nat) (hp : 2≤previous) (hn : previous<next)
    (f : Labels) (hf : f∈labels previous next n) (v : Nat) (hv : v∈corners f) :
    v=0 ∨ v=1 ∨ v=previous ∨ (next≤v ∧ v<next+n) := by
  induction n generalizing previous next with
  | zero =>
    have he : f=(0,1,previous) := List.mem_singleton.mp hf
    subst f
    simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at hv
    omega
  | succ n ih =>
    change f∈(previous,0,next)::(1,previous,next)::labels next (next+1) n at hf
    rcases List.mem_cons.mp hf with he|ht
    · subst f
      simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at hv
      omega
    · rcases List.mem_cons.mp ht with he|ht
      · subst f
        simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at hv
        omega
      · have h := ih next (next+1) (by omega) (by omega) ht
        omega

theorem incident_below (previous next n v : Nat) (hp : 2≤v) (hv : v<previous)
    (hn : previous<next) : incident (labels previous next n) v=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro f hf he
  have hmem : v∈corners f := of_decide_eq_true he
  have h := labels_corner_bounds previous next n (by omega) hn f hf v hmem
  omega

theorem incident_previous (previous next n : Nat) (hp : 2≤previous) (hn : previous<next) :
    incident (labels previous next n) previous=
      if n=0 then [(0,1,previous)] else [(previous,0,next),(1,previous,next)] := by
  cases n with
  | zero => simp [incident,labels,corners]
  | succ n =>
    have ht := incident_below next (next+1) n previous hp hn (by omega)
    simp only [labels,incident,List.filter_cons] at *
    simp only [corners,List.mem_cons,List.not_mem_nil,or_false,true_or,or_true,decide_true,ite_true] at *
    rw [ht]
    simp

theorem incident_first (previous next n : Nat) (hp : 2≤previous) (hn : previous<next) :
    incident (labels previous next (n+1)) next=currentStar previous next n := by
  have ht := incident_previous next (next+1) n (by omega) (by omega)
  have hleft : next∈corners (previous,0,next) := by simp [corners]
  have hright : next∈corners (1,previous,next) := by simp [corners]
  rw [labels,incident_cons,ite_eq_left hleft,incident_cons,ite_eq_left hright,ht]
  unfold currentStar
  split <;> rfl

theorem stars_bounds (previous next n : Nat) (s : Nat × List Labels)
    (hs : s∈stars previous next n) : next≤s.1 ∧ s.1<next+n := by
  induction n generalizing previous next with
  | zero => simp [stars] at hs
  | succ n ih =>
    rcases List.mem_cons.mp hs with he|ht
    · subst s; simp only; omega
    · have h := ih next (next+1) ht
      omega

theorem stars_incident (previous next n : Nat) (hp : 2≤previous) (hn : previous<next) :
    ∀ s, s∈stars previous next n → incident (labels previous next n) s.1=s.2 := by
  induction n generalizing previous next with
  | zero => intro s hs; simp [stars] at hs
  | succ n ih =>
    intro s hs
    change s∈(next,currentStar previous next n)::stars next (next+1) n at hs
    rcases List.mem_cons.mp hs with he|ht
    · subst s
      exact incident_first previous next n hp hn
    · have hb := stars_bounds next (next+1) n s ht
      have h0 : s.1≠0 := by omega
      have h1 : s.1≠1 := by omega
      have hp' : s.1≠previous := by omega
      have hn' : s.1≠next := by omega
      have htail := ih next (next+1) (by omega) (by omega) s ht
      simpa only [labels,incident,List.filter_cons,corners,List.mem_cons,List.not_mem_nil,
        or_false,h0,h1,hp',hn',false_or,decide_false,Bool.false_eq_true,ite_false] using htail

theorem stars_length (previous next n : Nat) : (stars previous next n).length=n := by
  induction n generalizing previous next with
  | zero => rfl
  | succ n ih => simp only [stars,List.length_cons,ih]

theorem stars_labels (previous next n : Nat) :
    (stars previous next n).map Prod.fst=(List.range n).map (fun i => next+i) := by
  induction n generalizing previous next with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map]
    simp only [stars,List.map_cons,List.map_map,ih,Function.comp_def,Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro i hi
    omega

theorem stars_coverage (previous next n v : Nat) :
    (∃ s, s∈stars previous next n ∧ s.1=v) ↔ next≤v ∧ v<next+n := by
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact stars_bounds previous next n s hs
  · intro h
    have hm : v∈(stars previous next n).map Prod.fst := by
      rw [stars_labels]
      exact List.mem_map.mpr ⟨v-next,List.mem_range.mpr (by omega),by omega⟩
    exact List.mem_map.mp hm

end ConvexUnfolding.SectionD.SourceIncidence
