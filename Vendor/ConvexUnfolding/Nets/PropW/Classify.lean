module

public import ConvexUnfolding.Nets.PropW.Expr
public import ConvexUnfolding.Nets.Exterior.CrossAssembly
public import ConvexUnfolding.Nets.Exterior.X1Rescale

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Symbolic `classify_pair` / `classify_first_order` (Python order), as decision trees

Planar points over expressions (`Q2E := Ex × Ex`) and symbolic versions of EXT's
`Ext.closedContains`, `Ext.insideSeg`, `Ext.segInter`, `Ext.interVerts`, `Ext.minQ2`,
`Ext.maxQ2`, `Ext.classifyPair` and `Ext.acceptFirstOrder` (`ConvexUnfolding.Nets.Exterior.CrossAssembly`).
Every rational comparison that decides the *shape* of the result (list filters, `eraseDups`,
`idxOf`, `find?`, `minQ2`) becomes a test of a `Br` tree; comparisons that only feed a Boolean
become `BEx` nodes.

Proved (no hypotheses):
* `classifyPairB_eval`: `mapC env (evalBr env (classifyPairB aa bb)) =
  Ext.classifyPair (aa.map (ev2 env)) (bb.map (ev2 env))`;
* `bev_acceptE`: `bev env (acceptE c val) = Ext.acceptFirstOrder (mapC env c) …`;
* `bev_cpaE`: the combination used by X1 for one cross-assembly pair.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.X1W

open ConvexUnfolding.SectionI.Ext

instance : Add Ex := ⟨Ex.add⟩
instance : Sub Ex := ⟨Ex.sub⟩
instance : Mul Ex := ⟨Ex.mul⟩
instance : Div Ex := ⟨Ex.div⟩
instance : Neg Ex := ⟨Ex.neg⟩

def c0 : Ex := .const 0

/-! ### Planar points over expressions -/

abbrev Q2E := Ex × Ex

def add2E (a b : Q2E) : Q2E := (a.1+b.1, a.2+b.2)
def sub2E (a b : Q2E) : Q2E := (a.1-b.1, a.2-b.2)
def scale2E (c : Ex) (a : Q2E) : Q2E := (c*a.1, c*a.2)
def dot2E (a b : Q2E) : Ex := a.1*b.1+a.2*b.2
def det2E (a b : Q2E) : Ex := a.1*b.2-a.2*b.1
def J2E (a : Q2E) : Q2E := (-a.2, a.1)
def z2 : Q2E := (c0, c0)

section Eval
variable (env : List Rat)

def ev2 (a : Q2E) : Q2 := (ev env a.1, ev env a.2)

theorem ev2_add2E (a b : Q2E) : ev2 env (add2E a b)=add2 (ev2 env a) (ev2 env b) := rfl
theorem ev2_sub2E (a b : Q2E) : ev2 env (sub2E a b)=sub2 (ev2 env a) (ev2 env b) := rfl
theorem ev2_scale2E (c : Ex) (a : Q2E) : ev2 env (scale2E c a)=scale2 (ev env c) (ev2 env a) := rfl
theorem ev_dot2E (a b : Q2E) : ev env (dot2E a b)=dot2 (ev2 env a) (ev2 env b) := rfl
theorem ev_det2E (a b : Q2E) : ev env (det2E a b)=det2 (ev2 env a) (ev2 env b) := rfl
theorem ev2_J2E (a : Q2E) : ev2 env (J2E a)=J2 (ev2 env a) := rfl
theorem ev2_z2 : ev2 env z2=(0,0) := rfl

theorem getD_map' {α β : Type} (f : α → β) (l : List α) (i : Nat) (d : α) :
    (l.map f).getD i (f d)=f (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases l[i]? <;> rfl

theorem ev2_getD (t : List Q2E) (i : Nat) : (t.map (ev2 env)).getD i (0,0)=ev2 env (t.getD i z2) :=
  getD_map' (ev2 env) t i z2

theorem headD_map' {α β : Type} (f : α → β) (l : List α) (d : α) : (l.map f).headD (f d)=f (l.headD d) := by
  cases l <;> rfl

/-! ### Folds of `min`/`max` -/

def minLE (l : List Ex) : Ex := l.foldl Ex.min (l.headD c0)
def maxLE (l : List Ex) : Ex := l.foldl Ex.max (l.headD c0)

theorem ev_foldl_min : ∀ (l : List Ex) (a : Ex), ev env (l.foldl Ex.min a)=(l.map (ev env)).foldl min (ev env a)
  | [], _ => rfl
  | b::l, a => ev_foldl_min l (Ex.min a b)
theorem ev_foldl_max : ∀ (l : List Ex) (a : Ex), ev env (l.foldl Ex.max a)=(l.map (ev env)).foldl max (ev env a)
  | [], _ => rfl
  | b::l, a => ev_foldl_max l (Ex.max a b)

theorem ev_minLE (l : List Ex) : ev env (minLE l)=minL (l.map (ev env)) := by
  rw [minLE,ev_foldl_min,minL,← headD_map' (ev env) l c0]; rfl
theorem ev_maxLE (l : List Ex) : ev env (maxLE l)=maxL (l.map (ev env)) := by
  rw [maxLE,ev_foldl_max,maxL,← headD_map' (ev env) l c0]; rfl

/-! ### Boolean folds and tree helpers -/

def allB {α : Type} (l : List α) (p : α → BEx) : BEx := l.foldr (fun a acc => .and (p a) acc) (.lit true)
def anyB {α : Type} (l : List α) (p : α → BEx) : BEx := l.foldr (fun a acc => .or (p a) acc) (.lit false)

theorem bev_allB {α : Type} (p : α → BEx) : ∀ l : List α, bev env (allB l p)=l.all (fun a => bev env (p a))
  | [] => rfl
  | a::l => by
    show (bev env (p a) && bev env (allB l p))=_
    rw [bev_allB p l]; rfl
theorem bev_anyB {α : Type} (p : α → BEx) : ∀ l : List α, bev env (anyB l p)=l.any (fun a => bev env (p a))
  | [] => rfl
  | a::l => by
    show (bev env (p a) || bev env (anyB l p))=_
    rw [bev_anyB p l]; rfl

def filterB {α : Type} (p : α → BEx) : List α → Br (List α)
  | [] => .ret []
  | a::l => .test (p a) ((filterB p l).bind (fun r => .ret (a::r))) (filterB p l)

theorem evalBr_filterB {α : Type} (p : α → BEx) :
    ∀ l : List α, evalBr env (filterB p l)=l.filter (fun a => bev env (p a))
  | [] => rfl
  | a::l => by
    show (if bev env (p a) then evalBr env ((filterB p l) >>= (fun r => .ret (a::r))) else
      evalBr env (filterB p l))=_
    rw [evalBr_bind,evalBr_filterB p l,List.filter_cons]
    cases bev env (p a) <;> rfl

def flatMapB {α β : Type} (f : α → Br (List β)) : List α → Br (List β)
  | [] => .ret []
  | a::l => (f a).bind (fun x => (flatMapB f l).bind (fun y => .ret (x++y)))

theorem evalBr_flatMapB {α β : Type} (f : α → Br (List β)) :
    ∀ l : List α, evalBr env (flatMapB f l)=l.flatMap (fun a => evalBr env (f a))
  | [] => rfl
  | a::l => by
    show evalBr env ((f a) >>= (fun x => (flatMapB f l) >>= (fun y => .ret (x++y))))=_
    rw [evalBr_bind,evalBr_bind,evalBr_flatMapB f l]; rfl

def findB {α : Type} (p : α → BEx) : List α → Br (Option α)
  | [] => .ret none
  | a::l => .test (p a) (.ret (some a)) (findB p l)

theorem evalBr_findB {α : Type} (p : α → BEx) :
    ∀ l : List α, evalBr env (findB p l)=l.find? (fun a => bev env (p a))
  | [] => rfl
  | a::l => by
    show (if bev env (p a) then some a else evalBr env (findB p l))=_
    rw [evalBr_findB p l,List.find?_cons]
    cases bev env (p a) <;> rfl

def foldlB {α β : Type} (f : β → α → Br β) : β → List α → Br β
  | b, [] => .ret b
  | b, a::l => (f b a).bind (fun b' => foldlB f b' l)

theorem evalBr_foldlB {α β γ : Type} (f : β → α → Br β) (g : γ → α → γ) (R : β → γ → Prop)
    (hstep : ∀ b c a, R b c → R (evalBr env (f b a)) (g c a)) :
    ∀ (l : List α) (b : β) (c : γ), R b c → R (evalBr env (foldlB f b l)) (l.foldl g c)
  | [], _, _, h => h
  | a::l, b, c, h => by
    show R (evalBr env ((f b a) >>= (fun b' => foldlB f b' l))) _
    rw [evalBr_bind]
    exact evalBr_foldlB f g R hstep l _ _ (hstep b c a h)

/-! ### Point equality, membership, positions, deduplication -/

def eq2B (a b : Q2E) : BEx := .and (.eq a.1 b.1) (.eq a.2 b.2)

theorem bev_eq2B (a b : Q2E) : bev env (eq2B a b)=(ev2 env a==ev2 env b) := rfl

def elemB (a : Q2E) (l : List Q2E) : BEx := anyB l (fun b => eq2B a b)

theorem elem_cons_or {α : Type} [BEq α] (a b : α) (l : List α) : List.elem a (b::l)=((a==b) || List.elem a l) := by
  rw [List.elem_cons]; cases a==b <;> rfl

theorem bev_elemB (a : Q2E) : ∀ l : List Q2E, bev env (elemB a l)=(l.map (ev2 env)).elem (ev2 env a)
  | [] => rfl
  | b::l => by
    show (bev env (eq2B a b) || bev env (elemB a l))=_
    rw [bev_elemB a l,bev_eq2B,List.map_cons,elem_cons_or]

def idxOfB (p : Q2E) : List Q2E → Br Nat
  | [] => .ret 0
  | a::l => .test (eq2B a p) (.ret 0) ((idxOfB p l).bind (fun n => .ret (n+1)))

theorem evalBr_idxOfB (p : Q2E) : ∀ l : List Q2E, evalBr env (idxOfB p l)=(l.map (ev2 env)).idxOf (ev2 env p)
  | [] => rfl
  | a::l => by
    show (if bev env (eq2B a p) then 0 else evalBr env ((idxOfB p l) >>= (fun n => .ret (n+1))))=_
    rw [evalBr_bind,evalBr_idxOfB p l,List.map_cons,List.idxOf_cons,bev_eq2B]; rfl

def eraseDupsB : Nat → List Q2E → Br (List Q2E)
  | 0, _ => .ret []
  | _+1, [] => .ret []
  | n+1, a::l => (filterB (fun b => .not (eq2B b a)) l).bind (fun r =>
      (eraseDupsB n r).bind (fun r' => .ret (a::r')))

theorem eraseDupsB_eval : ∀ (n : Nat) (l : List Q2E), l.length≤n →
    (evalBr env (eraseDupsB n l)).map (ev2 env)=(l.map (ev2 env)).eraseDups
  | 0, [], _ => rfl
  | 0, _::_, h => by simp at h
  | _+1, [], _ => rfl
  | n+1, a::l, h => by
    show (evalBr env ((filterB (fun b => .not (eq2B b a)) l) >>= (fun r =>
      (eraseDupsB n r) >>= (fun r' => .ret (a::r'))))).map (ev2 env)=_
    rw [evalBr_bind,evalBr_bind]
    show (ev2 env a)::(evalBr env (eraseDupsB n _)).map (ev2 env)=_
    rw [evalBr_filterB,eraseDupsB_eval n _ (Nat.le_trans (List.length_filter_le _ _) (by simp at h; omega)),
      List.map_cons,List.eraseDups_cons,List.filter_map]
    rfl

/-! ### `minQ2`, `maxQ2` -/

def ltQ2B (p q : Q2E) : BEx := .or (.lt p.1 q.1) (.and (.eq p.1 q.1) (.lt p.2 q.2))

theorem bev_ltQ2B (p q : Q2E) : bev env (ltQ2B p q)=ltQ2 (ev2 env p) (ev2 env q) := rfl

def minQ2B (l : List Q2E) : Br Q2E := foldlB (fun a b => .test (ltQ2B b a) (.ret b) (.ret a)) (l.headD z2) l
def maxQ2B (l : List Q2E) : Br Q2E := foldlB (fun a b => .test (ltQ2B a b) (.ret b) (.ret a)) (l.headD z2) l

theorem minQ2B_eval (l : List Q2E) : ev2 env (evalBr env (minQ2B l))=minQ2 (l.map (ev2 env)) := by
  unfold minQ2B minQ2
  have hh : (l.map (ev2 env)).headD (0,0)=ev2 env (l.headD z2) := headD_map' (ev2 env) l z2
  rw [List.foldl_map,hh]
  refine evalBr_foldlB env _ _ (fun b c => ev2 env b=c) ?_ l _ _ rfl
  intro b c a h
  subst h
  show ev2 env (if bev env (ltQ2B a b) then a else b)=_
  rw [bev_ltQ2B]
  cases ltQ2 (ev2 env a) (ev2 env b) <;> rfl

theorem maxQ2B_eval (l : List Q2E) : ev2 env (evalBr env (maxQ2B l))=maxQ2 (l.map (ev2 env)) := by
  unfold maxQ2B maxQ2
  have hh : (l.map (ev2 env)).headD (0,0)=ev2 env (l.headD z2) := headD_map' (ev2 env) l z2
  rw [List.foldl_map,hh]
  refine evalBr_foldlB env _ _ (fun b c => ev2 env b=c) ?_ l _ _ rfl
  intro b c a h
  subst h
  show ev2 env (if bev env (ltQ2B b a) then a else b)=_
  rw [bev_ltQ2B]
  cases ltQ2 (ev2 env b) (ev2 env a) <;> rfl

/-! ### `closed_triangle_contains`, `segment_intersection`, `intersection_vertices` -/

def closedContainsB (t : List Q2E) (p : Q2E) : BEx :=
  allB [0,1,2] (fun i => .le c0 (det2E (sub2E (t.getD ((i+1)%3) z2) (t.getD i z2)) (sub2E p (t.getD i z2))))

theorem bev_closedContainsB (t : List Q2E) (p : Q2E) :
    bev env (closedContainsB t p)=closedContains (t.map (ev2 env)) (ev2 env p) := by
  rw [closedContainsB,bev_allB,closedContains]
  simp only [ev2_getD]; rfl

def insideSegB (p x y : Q2E) : BEx :=
  .and (.eq (det2E (sub2E y x) (sub2E p x)) c0) (.le (dot2E (sub2E p x) (sub2E p y)) c0)

theorem bev_insideSegB (p x y : Q2E) : bev env (insideSegB p x y)=insideSeg (ev2 env p) (ev2 env x) (ev2 env y) := rfl

def segInterB (a b c d : Q2E) : Br (List Q2E) :=
  let u := sub2E b a
  let v := sub2E d c
  let cr := det2E u v
  let w := sub2E c a
  let t := det2E w v/cr
  let s := det2E w u/cr
  .test (.not (.eq cr c0))
    (.test (.and (.le c0 t) (.and (.le t (.const 1)) (.and (.le c0 s) (.le s (.const 1)))))
      (.ret [add2E a (scale2E t u)]) (.ret []))
    (.test (.not (.eq (det2E u w) c0)) (.ret [])
      (filterB (fun p => .and (insideSegB p a b) (insideSegB p c d)) [a,b,c,d]))

theorem ev_div (a b : Ex) : ev env (a/b)=ev env a/ev env b := rfl
theorem ev_c0 : ev env c0=0 := rfl
theorem ev_const (q : Rat) : ev env (.const q)=q := rfl

def crR (a b c d : Q2) : Rat := det2 (sub2 b a) (sub2 d c)
def dwR (a b c : Q2) : Rat := det2 (sub2 b a) (sub2 c a)
def tR (a b c d : Q2) : Rat := det2 (sub2 c a) (sub2 d c)/crR a b c d
def sR (a b c d : Q2) : Rat := det2 (sub2 c a) (sub2 b a)/crR a b c d

theorem segInter_staged (a b c d : Q2) : segInter a b c d=
    if crR a b c d≠0 then
      (if 0≤tR a b c d ∧ tR a b c d≤1 ∧ 0≤sR a b c d ∧ sR a b c d≤1 then [add2 a (scale2 (tR a b c d) (sub2 b a))] else [])
    else if dwR a b c≠0 then [] else [a,b,c,d].filter (fun p => insideSeg p a b && insideSeg p c d) := rfl

theorem segInterB_eval (a b c d : Q2E) :
    (evalBr env (segInterB a b c d)).map (ev2 env)=segInter (ev2 env a) (ev2 env b) (ev2 env c) (ev2 env d) := by
  rw [segInter_staged]
  have k0 : bev env (.not (.eq (det2E (sub2E b a) (sub2E d c)) c0))=
      decide (crR (ev2 env a) (ev2 env b) (ev2 env c) (ev2 env d)≠0) := by
    rw [decide_not]; rfl
  have k1 : bev env (.not (.eq (det2E (sub2E b a) (sub2E c a)) c0))=
      decide (dwR (ev2 env a) (ev2 env b) (ev2 env c)≠0) := by
    rw [decide_not]; rfl
  have k4 : bev env (.and (.le c0 (det2E (sub2E c a) (sub2E d c)/det2E (sub2E b a) (sub2E d c)))
      (.and (.le (det2E (sub2E c a) (sub2E d c)/det2E (sub2E b a) (sub2E d c)) (.const 1))
      (.and (.le c0 (det2E (sub2E c a) (sub2E b a)/det2E (sub2E b a) (sub2E d c)))
        (.le (det2E (sub2E c a) (sub2E b a)/det2E (sub2E b a) (sub2E d c)) (.const 1)))))=
      decide (0≤tR (ev2 env a) (ev2 env b) (ev2 env c) (ev2 env d) ∧ tR (ev2 env a) (ev2 env b) (ev2 env c) (ev2 env d)≤1 ∧
        0≤sR (ev2 env a) (ev2 env b) (ev2 env c) (ev2 env d) ∧ sR (ev2 env a) (ev2 env b) (ev2 env c) (ev2 env d)≤1) := by
    rw [Bool.decide_and,Bool.decide_and,Bool.decide_and]; rfl
  unfold segInterB
  simp only [evalBr]
  rw [k0,k1,k4]
  by_cases h0 : crR (ev2 env a) (ev2 env b) (ev2 env c) (ev2 env d)≠0
  · rw [ite_eq_left h0,ite_eq_left (decide_eq_true h0)]
    by_cases h2 : (0≤tR (ev2 env a) (ev2 env b) (ev2 env c) (ev2 env d) ∧ tR (ev2 env a) (ev2 env b) (ev2 env c) (ev2 env d)≤1 ∧
        0≤sR (ev2 env a) (ev2 env b) (ev2 env c) (ev2 env d) ∧ sR (ev2 env a) (ev2 env b) (ev2 env c) (ev2 env d)≤1)
    · rw [ite_eq_left h2,ite_eq_left (decide_eq_true h2)]; rfl
    · rw [ite_eq_right h2,ite_eq_right (by rw [decide_eq_false h2]; exact Bool.false_ne_true)]; rfl
  · rw [ite_eq_right h0,ite_eq_right (by rw [decide_eq_false h0]; exact Bool.false_ne_true)]
    by_cases h1 : dwR (ev2 env a) (ev2 env b) (ev2 env c)≠0
    · rw [ite_eq_left h1,ite_eq_left (decide_eq_true h1)]; rfl
    · rw [ite_eq_right h1,ite_eq_right (by rw [decide_eq_false h1]; exact Bool.false_ne_true),evalBr_filterB]
      show _=List.filter _ ([a,b,c,d].map (ev2 env))
      rw [List.filter_map]
      rfl

def segAll (a b : List Q2E) : Br (List Q2E) :=
  flatMapB (fun i => flatMapB (fun j =>
    segInterB (a.getD i z2) (a.getD ((i+1)%3) z2) (b.getD j z2) (b.getD ((j+1)%3) z2)) [0,1,2]) [0,1,2]

theorem segAll_eval (a b : List Q2E) : (evalBr env (segAll a b)).map (ev2 env)=
    [0,1,2].flatMap (fun i => [0,1,2].flatMap (fun j =>
      segInter ((a.map (ev2 env)).getD i (0,0)) ((a.map (ev2 env)).getD ((i+1)%3) (0,0))
        ((b.map (ev2 env)).getD j (0,0)) ((b.map (ev2 env)).getD ((j+1)%3) (0,0)))) := by
  rw [segAll,evalBr_flatMapB,List.map_flatMap]
  simp only [evalBr_flatMapB,List.map_flatMap,segInterB_eval,ev2_getD]

def interVertsB (a b : List Q2E) : Br (List Q2E) := do
  let l1 ← filterB (closedContainsB b) a
  let l2 ← filterB (closedContainsB a) b
  let l3 ← segAll a b
  eraseDupsB (l1++l2++l3).length (l1++l2++l3)

theorem interVertsB_eval (a b : List Q2E) :
    (evalBr env (interVertsB a b)).map (ev2 env)=interVerts (a.map (ev2 env)) (b.map (ev2 env)) := by
  show (evalBr env ((filterB (closedContainsB b) a) >>= (fun l1 => (filterB (closedContainsB a) b) >>=
    (fun l2 => (segAll a b) >>= (fun l3 => eraseDupsB (l1++l2++l3).length (l1++l2++l3)))))).map (ev2 env)=_
  rw [evalBr_bind,evalBr_bind,evalBr_bind,eraseDupsB_eval env _ _ (Nat.le_refl _),interVerts,
    List.map_append,List.map_append,evalBr_filterB,evalBr_filterB,segAll_eval,List.filter_map,
    List.filter_map]
  simp only [bev_closedContainsB]
  rfl

/-! ### `classify_pair` -/

abbrev RowE := Nat × Nat × Q2E

inductive ContactE where
  | disjoint
  | overlap
  | point (rows : List RowE)
  | edge (rows : List RowE)
  | unexpected

def mapRow (r : RowE) : Row := (r.1, r.2.1, ev2 env r.2.2)

def mapC : ContactE → Contact
  | .disjoint => .disjoint
  | .overlap => .overlap
  | .point rows => .point (rows.map (mapRow env))
  | .edge rows => .edge (rows.map (mapRow env))
  | .unexpected => .unexpected

end Eval

def boxGapE (aa bb : List Q2E) (c : Q2E → Ex) : Ex :=
  Ex.max (minLE (bb.map c)-maxLE (aa.map c)) (minLE (aa.map c)-maxLE (bb.map c))

def candE (aa bb : List Q2E) : List (Q2E × Ex) :=
  [aa, bb].flatMap (fun t => [0,1,2].flatMap (fun k => [(-1 : Rat), 1].map (fun sg =>
    let ed := sub2E (t.getD ((k+1)%3) z2) (t.getD k z2)
    (scale2E (.const sg) ed, minLE (aa.flatMap (fun x => bb.map (fun y => .const sg*det2E ed (sub2E y x))))))))

/-- The part of `classify_pair` after the separating-axis tests. -/
def tailB (aa bb : List Q2E) (axes : List Q2E) : Br ContactE := do
  let vs ← interVertsB aa bb
  let cp ← filterB (fun p => elemB p bb) aa
  let common ← eraseDupsB cp.length cp
  if vs.length=1 then
    let p := vs.headD z2
    .test (elemB p common)
      (do let i ← idxOfB p aa; let j ← idxOfB p bb; pure (.point (axes.map (fun q => (i, j, q)))))
      (pure .unexpected)
  else if 2≤vs.length then do
    let p ← minQ2B vs
    let r ← maxQ2B vs
    if common.length=2 then
      .test (.and (elemB p common) (.and (elemB r common)
          (allB vs (fun z => .eq (det2E (sub2E r p) (sub2E z p)) c0))))
        (do
          let o ← findB (fun q => .eq (det2E q (sub2E r p)) c0) axes
          match o with
          | some q => do
            let i ← idxOfB p aa
            let j ← idxOfB p bb
            let i' ← idxOfB r aa
            let j' ← idxOfB r bb
            pure (.edge [(i, j, q), (i', j', q)])
          | none => pure .unexpected)
        (pure .unexpected)
    else pure .unexpected
  else pure .unexpected

def classifyPairB (aa bb : List Q2E) : Br ContactE :=
  .test (.or (.lt c0 (boxGapE aa bb Prod.fst)) (.lt c0 (boxGapE aa bb Prod.snd))) (.ret .disjoint) <|
  .test (anyB (candE aa bb) (fun c => .lt c0 c.2)) (.ret .disjoint) <|
  (filterB (fun c => .eq c.2 c0) (candE aa bb)).bind (fun ax =>
    if (ax.map Prod.fst).isEmpty then .ret .overlap else tailB aa bb (ax.map Prod.fst))

/-! ### Staged form of `Ext.classifyPair` (definitionally equal) -/

def boxGapR (aa bb : List Q2) (c : Q2 → Rat) : Rat :=
  max (minL (bb.map c)-maxL (aa.map c)) (minL (aa.map c)-maxL (bb.map c))

def candR (aa bb : List Q2) : List (Q2 × Rat) :=
  [aa, bb].flatMap (fun t => [0,1,2].flatMap (fun k => [(-1 : Rat), 1].map (fun sg =>
    let ed := sub2 (t.getD ((k+1)%3) (0,0)) (t.getD k (0,0))
    (scale2 sg ed, minL (aa.flatMap (fun x => bb.map (fun y => sg*det2 ed (sub2 y x))))))))

def tailR (aa bb : List Q2) (axes : List Q2) : Contact :=
  let vs := interVerts aa bb
  let common := (aa.filter (fun p => bb.contains p)).eraseDups
  if vs.length=1 then
    let p := vs.headD (0,0)
    if common.contains p then .point (axes.map (fun q => (aa.idxOf p, bb.idxOf p, q))) else .unexpected
  else if 2≤vs.length then
    let p := minQ2 vs
    let r := maxQ2 vs
    if common.length=2 ∧ common.contains p ∧ common.contains r ∧ vs.all (fun z => decide (det2 (sub2 r p) (sub2 z p)=0)) then
      match axes.find? (fun q => decide (det2 q (sub2 r p)=0)) with
      | some q => .edge [(aa.idxOf p, bb.idxOf p, q), (aa.idxOf r, bb.idxOf r, q)]
      | none => .unexpected
    else .unexpected
  else .unexpected

theorem classifyPair_staged (aa bb : List Q2) : classifyPair aa bb=
    if 0<boxGapR aa bb Prod.fst ∨ 0<boxGapR aa bb Prod.snd then .disjoint else
    if (candR aa bb).any (fun c => decide (0<c.2)) then .disjoint else
    if ((candR aa bb).filter (fun c => decide (c.2=0))).map Prod.fst |>.isEmpty then .overlap else
    tailR aa bb (((candR aa bb).filter (fun c => decide (c.2=0))).map Prod.fst) := rfl

section Eval2
variable (env : List Rat)

theorem boxGapE_eval (aa bb : List Q2E) (c : Q2E → Ex) (c' : Q2 → Rat) (hc : ∀ p, ev env (c p)=c' (ev2 env p)) :
    ev env (boxGapE aa bb c)=boxGapR (aa.map (ev2 env)) (bb.map (ev2 env)) c' := by
  have h1 : ∀ l : List Q2E, (l.map c).map (ev env)=(l.map (ev2 env)).map c' := by
    intro l; simp only [List.map_map]; exact List.map_congr_left (fun p _ => hc p)
  show Max.max (ev env (minLE (bb.map c))-ev env (maxLE (aa.map c)))
    (ev env (minLE (aa.map c))-ev env (maxLE (bb.map c)))=_
  rw [ev_minLE,ev_maxLE,ev_minLE,ev_maxLE,h1,h1]; rfl

def mapCand (c : Q2E × Ex) : Q2 × Rat := (ev2 env c.1, ev env c.2)

theorem candE_eval (aa bb : List Q2E) : (candE aa bb).map (mapCand env)=candR (aa.map (ev2 env)) (bb.map (ev2 env)) := by
  unfold candE candR
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.map_map,ev2_getD,
    List.flatMap_map]
  simp only [List.map_cons,List.map_nil,Function.comp_def,mapCand,ev2_scale2E,ev_minLE,List.map_flatMap,
    List.map_map]
  rfl

theorem tailB_eval (aa bb axes : List Q2E) :
    mapC env (evalBr env (tailB aa bb axes))=tailR (aa.map (ev2 env)) (bb.map (ev2 env)) (axes.map (ev2 env)) := by
  have hvs := interVertsB_eval env aa bb
  have hcp : (evalBr env (filterB (fun p => elemB p bb) aa)).map (ev2 env)=
      (aa.map (ev2 env)).filter (fun p => (bb.map (ev2 env)).contains p) := by
    rw [evalBr_filterB,List.filter_map]
    congr 1
    congr 1
    funext p
    exact bev_elemB env p bb
  unfold tailB tailR
  rw [evalBr_bind,evalBr_bind,evalBr_bind]
  generalize hV : evalBr env (interVertsB aa bb)=vs at hvs
  generalize hC : evalBr env (filterB (fun p => elemB p bb) aa)=cp at hcp
  have hcom := eraseDupsB_eval env cp.length cp (Nat.le_refl _)
  generalize hD : evalBr env (eraseDupsB cp.length cp)=common at hcom
  rw [← hvs,← hcp,← hcom]
  simp only [List.length_map]
  by_cases h1 : vs.length=1
  · simp only [h1,ite_true]
    show mapC env (if bev env (elemB (vs.headD z2) common) then _ else _)=_
    rw [bev_elemB,← headD_map' (ev2 env) vs z2,ev2_z2]
    simp only [List.contains]
    by_cases hc : List.elem ((vs.map (ev2 env)).headD (0,0)) (common.map (ev2 env))=true
    · rw [ite_eq_left hc,ite_eq_left hc,evalBr_bind,evalBr_bind,evalBr_idxOfB,evalBr_idxOfB,
        ← headD_map' (ev2 env) vs z2,ev2_z2]
      simp only [evalBr_pure,mapC,List.map_map]
      rfl
    · rw [ite_eq_right hc,ite_eq_right hc]
      rfl
  · simp only [h1,ite_false]
    by_cases h2 : 2≤vs.length
    · simp only [h2,ite_true]
      rw [evalBr_bind,evalBr_bind]
      have hp := minQ2B_eval env vs
      have hr := maxQ2B_eval env vs
      generalize evalBr env (minQ2B vs)=p at hp
      generalize evalBr env (maxQ2B vs)=r at hr
      rw [← hp,← hr]
      by_cases h3 : common.length=2
      · simp only [h3,ite_true,true_and]
        show mapC env (if (bev env (elemB p common) && (bev env (elemB r common) &&
          bev env (allB vs (fun z => .eq (det2E (sub2E r p) (sub2E z p)) c0)))) then _ else _)=_
        rw [bev_elemB,bev_elemB,bev_allB]
        have hall : (vs.all fun a => bev env (.eq (det2E (sub2E r p) (sub2E a p)) c0))=
            (vs.map (ev2 env)).all (fun z => decide (det2 (sub2 (ev2 env r) (ev2 env p)) (sub2 z (ev2 env p))=0)) := by
          rw [List.all_map]; rfl
        rw [hall]
        by_cases h4 : ((common.map (ev2 env)).contains (ev2 env p) ∧ (common.map (ev2 env)).contains (ev2 env r) ∧
            (vs.map (ev2 env)).all (fun z => decide (det2 (sub2 (ev2 env r) (ev2 env p)) (sub2 z (ev2 env p))=0)))
        · obtain ⟨q1,q2,q3⟩ := h4
          have hc : (List.elem (ev2 env p) (common.map (ev2 env)) && (List.elem (ev2 env r) (common.map (ev2 env)) &&
              (vs.map (ev2 env)).all (fun z => decide (det2 (sub2 (ev2 env r) (ev2 env p)) (sub2 z (ev2 env p))=0))))=true := by
            simp only [List.contains] at q1 q2; rw [q1,q2,q3]; rfl
          rw [ite_eq_left hc,ite_eq_left ⟨q1,q2,q3⟩,evalBr_bind,evalBr_findB]
          have hf : (axes.map (ev2 env)).find? (fun q => decide (det2 q (sub2 (ev2 env r) (ev2 env p))=0))=
              (axes.find? (fun a => bev env (.eq (det2E a (sub2E r p)) c0))).map (ev2 env) := by
            rw [List.find?_map]; rfl
          rw [hf]
          cases axes.find? (fun a => bev env (.eq (det2E a (sub2E r p)) c0)) with
          | none => rfl
          | some q =>
            show mapC env (evalBr env ((idxOfB p aa) >>= (fun i => (idxOfB p bb) >>= (fun j =>
              (idxOfB r aa) >>= (fun i' => (idxOfB r bb) >>= (fun j' => pure (ContactE.edge [(i,j,q),(i',j',q)])))))))=_
            rw [evalBr_bind,evalBr_bind,evalBr_bind,evalBr_bind,evalBr_idxOfB,evalBr_idxOfB,evalBr_idxOfB,
              evalBr_idxOfB]
            rfl
        · have hc : (List.elem (ev2 env p) (common.map (ev2 env)) && (List.elem (ev2 env r) (common.map (ev2 env)) &&
              (vs.map (ev2 env)).all (fun z => decide (det2 (sub2 (ev2 env r) (ev2 env p)) (sub2 z (ev2 env p))=0))))=false := by
            simp only [List.contains] at h4
            cases e1 : List.elem (ev2 env p) (common.map (ev2 env)) <;>
              cases e2 : List.elem (ev2 env r) (common.map (ev2 env)) <;>
              cases e3 : (vs.map (ev2 env)).all (fun z => decide (det2 (sub2 (ev2 env r) (ev2 env p)) (sub2 z (ev2 env p))=0)) <;>
              first | rfl | exact (h4 ⟨e1,e2,e3⟩).elim
          rw [ite_eq_right (by rw [hc]; exact Bool.false_ne_true),ite_eq_right h4]
          rfl
      · simp only [h3,ite_false,false_and]
        rfl
    · simp only [h2,ite_false]
      rfl

theorem classifyPairB_eval (aa bb : List Q2E) :
    mapC env (evalBr env (classifyPairB aa bb))=classifyPair (aa.map (ev2 env)) (bb.map (ev2 env)) := by
  rw [classifyPair_staged]
  have hx := boxGapE_eval env aa bb Prod.fst Prod.fst (fun _ => rfl)
  have hy := boxGapE_eval env aa bb Prod.snd Prod.snd (fun _ => rfl)
  have hcand := candE_eval env aa bb
  unfold classifyPairB
  show mapC env (if (decide (ev env c0<ev env (boxGapE aa bb Prod.fst)) ||
    decide (ev env c0<ev env (boxGapE aa bb Prod.snd))) then _ else _)=_
  rw [hx,hy]
  have hz : ev env c0=(0:Rat) := rfl
  rw [hz]
  by_cases h1 : 0<boxGapR (aa.map (ev2 env)) (bb.map (ev2 env)) Prod.fst ∨
      0<boxGapR (aa.map (ev2 env)) (bb.map (ev2 env)) Prod.snd
  · rw [ite_eq_left h1,ite_eq_left (by simpa using h1)]; rfl
  · rw [ite_eq_right h1,ite_eq_right (by simpa using h1)]
    show mapC env (if bev env (anyB (candE aa bb) (fun c => .lt c0 c.2)) then _ else _)=_
    rw [bev_anyB,← hcand,List.any_map]
    have hany : ((candE aa bb).any fun a => bev env (.lt c0 a.2))=
        ((candE aa bb).any ((fun c => decide (0<c.2)) ∘ mapCand env)) := rfl
    rw [hany]
    cases ((candE aa bb).any ((fun c => decide (0<c.2)) ∘ mapCand env))
    · simp only [Bool.false_eq_true,ite_false]
      show mapC env (evalBr env ((filterB (fun c => .eq c.2 c0) (candE aa bb)) >>= _))=_
      rw [evalBr_bind,evalBr_filterB,List.filter_map,List.map_map]
      have hfil : ((candE aa bb).filter fun a => bev env (.eq a.2 c0))=
          (candE aa bb).filter ((fun c => decide (c.2=0)) ∘ mapCand env) := rfl
      rw [hfil]
      generalize (candE aa bb).filter ((fun c => decide (c.2=0)) ∘ mapCand env)=ax
      have hax : ax.map (Prod.fst ∘ mapCand env)=(ax.map Prod.fst).map (ev2 env) := by
        rw [List.map_map]; rfl
      rw [hax]
      simp only [List.isEmpty_map]
      cases ax.isEmpty
      · simp only [Bool.false_eq_true,ite_false]; exact tailB_eval env aa bb _
      · rfl
    · rfl

/-! ### `classify_first_order` -/

def acceptE (c : ContactE) (val : RowE → Ex) : BEx :=
  match c with
  | .disjoint => .lit true
  | .overlap => .lit false
  | .point rows => .and (allB rows (fun r => .not (.eq (val r) c0))) (anyB rows (fun r => .lt c0 (val r)))
  | .edge rows => .and (allB rows (fun r => .not (.eq (val r) c0))) (allB rows (fun r => .lt c0 (val r)))
  | .unexpected => .lit false

theorem bev_acceptE (c : ContactE) (val : RowE → Ex) (val' : Row → Rat)
    (hv : ∀ r, ev env (val r)=val' (mapRow env r)) :
    bev env (acceptE c val)=acceptFirstOrder (mapC env c) val' := by
  cases c with
  | disjoint => rfl
  | overlap => rfl
  | unexpected => rfl
  | point rows =>
    show (bev env (allB rows _) && bev env (anyB rows _))=_
    rw [bev_allB,bev_anyB]
    show _=((rows.map (mapRow env)).all _ && (rows.map (mapRow env)).any _)
    rw [List.all_map,List.any_map]
    congr 1
    · congr 1; funext r; simp [bev,hv,c0,ev]
    · congr 1; funext r; simp [bev,hv,c0,ev]
  | edge rows =>
    show (bev env (allB rows _) && bev env (allB rows _))=_
    rw [bev_allB,bev_allB]
    show _=((rows.map (mapRow env)).all _ && (rows.map (mapRow env)).all _)
    rw [List.all_map,List.all_map]
    congr 1
    · congr 1; funext r; simp [bev,hv,c0,ev]
    · congr 1; funext r; simp [bev,hv,c0,ev]

/-- One cross-assembly pair of X1: classification and first-order acceptance, as one `BEx`. -/
def cpaE (aa bb : List Q2E) (vf vg : Nat → Q2E) : BEx :=
  flat ((classifyPairB aa bb).bind (fun c => .ret (acceptE c (fun r => det2E r.2.2 (sub2E (vg r.2.1) (vf r.1))))))

theorem bev_cpaE (aa bb : List Q2E) (vf vg : Nat → Q2E) :
    bev env (cpaE aa bb vf vg)=acceptFirstOrder (classifyPair (aa.map (ev2 env)) (bb.map (ev2 env)))
      (fun r => det2 r.2.2 (sub2 (ev2 env (vg r.2.1)) (ev2 env (vf r.1)))) := by
  rw [cpaE,bev_flat]
  show bev env (evalBr env ((classifyPairB aa bb) >>= _))=_
  rw [evalBr_bind,← classifyPairB_eval]
  exact bev_acceptE env _ _ _ (fun _ => rfl)

end Eval2

end ConvexUnfolding.SectionI.X1W
