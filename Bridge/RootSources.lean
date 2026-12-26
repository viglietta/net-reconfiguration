import Bridge.RootBudget
import ConvexUnfolding.Polyhedron.Source.SourcePlacement

namespace Bridge.RootSources
open ConvexUnfolding MaskAdapter SingleCut TriangleSemantics PlaneRigidity
open Bridge.RootCut

private theorem sameSum {a b : List Rat} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; grind only
  | trans _ _ x y => exact x.trans y

private theorem split (g : Sample) (outer inner : List Nat) (p : g.S.Perm (outer ++ inner)) :
    g.part g.S = g.part outer - (inner.map fun i => g.κ i * g.proj i).sum := by
  have a : g.part g.S = g.part outer + g.part inner := by
    unfold Sample.part
    rw [sameSum (p.map _),List.map_append]
    generalize inner.map _ = u
    generalize outer.map _ = v
    induction v with
    | nil => simp [Rat.zero_add]
    | cons i v ih => rw [List.cons_append,List.sum_cons,List.sum_cons,ih]; grind only
  have b : g.part inner = -(inner.map fun i => g.κ i * g.proj i).sum := by
    clear a p
    unfold Sample.part Sample.proj
    induction inner with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold dot sub
      grind only
  rw [a,b]
  grind only

def O : Point Rat := (1/2,SectionC.SourcePlacement.centerY)
def dist (g : Sample) : Rat := dot g.axis (sub O (g.pos g.x))
def dx (g : Sample) (i : Nat) := (g.pos i).1 - O.1
def dy (g : Sample) (i : Nat) := (g.pos i).2 - O.2

theorem project (g : Sample) (i : Nat) :
    g.proj i = dist g + g.axis.1 * dx g i + g.axis.2 * dy g i := by
  unfold Sample.proj dist dx dy dot sub
  grind only

def Side (M : Mesh) (h : List Bool) (ν w : Rat) (B L root : Nat) (xs : List Nat) : Prop :=
  ∃ (g : Sample) (outer : List Nat) (E ε : Rat),
    AtCut M h w g ∧ g.x = root ∧ g.S.Perm (outer ++ xs) ∧
    1/32 ≤ dist g ∧ E ≤ w/1000000 ∧ 0 ≤ ε ∧ 48*ν*ε ≤ w/1024 ∧
    g.axis.1*g.axis.1 + g.axis.2*g.axis.2 ≤ 256 ∧
    (∀ i ∈ xs, 0 ≤ g.κ i) ∧ (∀ i ∈ xs, dx g i*dx g i + dy g i*dy g i ≤ ε*ε) ∧
    (L:Rat)*w-E/4 ≤ (xs.map g.κ).sum ∧ (xs.map g.κ).sum ≤ 3*ν ∧
    g.part outer ≤ ((B:Rat)*w+w/64)*dist g

variable {M : Mesh} {h : List Bool} {ν w Δ : Rat}

theorem side {B L root : Nat} {xs : List Nat} (s : Side M h ν w B L root xs) :
    RootBudget.Side M h ν w B L := by
  obtain ⟨g,ext,E,ε,test,_,perm,d,e,ep,tiny,len,pos,near,low,cap,extra⟩ := s
  refine ⟨g.part g.S,dist g,E,ε,g.axis.1,g.axis.2,xs,g.κ,dx g,dy g,⟨g,test,rfl⟩,
    d,e,ep,tiny,len,pos,near,low,cap,?_⟩
  rw [split g ext xs perm]
  simp only [project]
  grind only

def Top (M : Mesh) (h : List Bool) (ν w Δ : Rat) : Prop :=
  ∃ (g : Sample) (outer : List Nat) (E : Rat),
    AtCut M h w g ∧ g.x = 2 ∧ g.S.Perm (outer ++ [3]) ∧
    1/16 ≤ g.proj 3 ∧ E ≤ w/1000000 ∧ ν/2-E/4 ≤ g.κ 3 ∧
    g.part outer ≤ (Δ+w/64)*g.proj 3

theorem top (t : Top M h ν w Δ) : RootBudget.Top M h ν w Δ := by
  obtain ⟨g,ext,E,test,_,perm,d,e,mass,extra⟩ := t
  refine ⟨g.part g.S,g.proj 3,E,g.κ 3,0,⟨g,test,rfl⟩,d,e,mass,Rat.le_refl,?_⟩
  rw [split g ext [3] perm]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  grind only

variable {ι V : Type} {d : Problem ι} {m : Nat} {b : Body d V m} {F : Frame M}
  (lab : Numbering b F) (T k : Nat) (ν : Rat)

open Classical in
noncomputable def owned (p : V → Prop) := (b.all.filter (fun v => decide (p v))).map lab.num

structure Data : Prop where
  positive : 0 < ν
  third : ∀ a : Masks.Mask m, RouteValid M (hinges a) (traversal M (hinges a)) →
    F.Locked (hinges a) → Reach (ThirdRoot.graph F (hinges a)) 3 2 →
    Top M (hinges a) ν (ν/(T:Rat)) ((k:Rat)*(ν/(T:Rat)))
  left : ∀ a : Masks.Mask m, RouteValid M (hinges a) (traversal M (hinges a)) →
    F.Locked (hinges a) → F.index.kept (hinges a) 2 3 →
    T+k < mass b.all b.w (b.side a) →
    Side M (hinges a) ν (ν/(T:Rat)) (T+k) (mass b.all b.w (b.side a)) 0 (owned lab (b.side a))
  right : ∀ a : Masks.Mask m, RouteValid M (hinges a) (traversal M (hinges a)) →
    F.Locked (hinges a) → F.index.kept (hinges a) 2 3 →
    2*T+k < mass b.all b.w (fun v => Reach (b.edges a) v b.right) →
    Side M (hinges a) ν (ν/(T:Rat)) (2*T+k)
      (mass b.all b.w (fun v => Reach (b.edges a) v b.right)) 1
      (owned lab (fun v => Reach (b.edges a) v b.right))

variable {lab T k ν}

theorem bind (facts : Data lab T k ν) : RootBudget.Data b F T k ν :=
  ⟨facts.positive,fun a r l o => top (facts.third a r l o),
    fun a r l i o => side (facts.left a r l i o),
    fun a r l i o => side (facts.right a r l i o)⟩

end Bridge.RootSources
