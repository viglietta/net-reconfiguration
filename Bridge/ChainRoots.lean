import Bridge.ChainPosition
import Bridge.RootSources

namespace Bridge.ChainRoots
open SingleCut Padded ConvexUnfolding MaskAdapter
open SectionC.DyadicBounds
open Bridge.RootCut Bridge.RootSources

variable {ι : Type} {m : Nat} {mesh : Mesh} {F : Frame mesh}
  (d : Problem ι) (t : Labels d m) (test : Masks.Mask m → Bool)
  (lab : Numbering (body d t test) F) (p q L : Nat)

noncomputable abbrev PlanFor := body d t test

def Top (mask : List Bool) : Prop :=
  ∃ (g : Sample) (outer : List Nat),
    AtCut mesh mask (Chain.unit d) g ∧ g.x = 2 ∧ g.S.Perm (outer ++ [3]) ∧
    1/16 ≤ g.proj 3 ∧ g.κ 3 = Chain.κ d p q .first ∧
    g.part outer ≤ ((h d:Rat)*Chain.unit d+Chain.unit d/64)*g.proj 3

def Side (mask : List Bool) (B root : Nat) (owns : Point d → Prop) : Prop :=
  ∃ (g : Sample) (outer : List Nat),
    AtCut mesh mask (Chain.unit d) g ∧ g.x = root ∧ g.S.Perm (outer ++ owned lab owns) ∧
    1/32 ≤ dist g ∧
    (∀ v ∈ (PlanFor d t test).all, owns v →
      g.κ (lab.num v) = Chain.κ d p q v ∧ g.pos (lab.num v) = Chain.pos d p v) ∧
    g.part outer ≤ ((B:Rat)*Chain.unit d + Chain.unit d/64)*dist g

private theorem axis_bound {mask : List Bool} {u : Rat} {g : Sample}
    (cut : AtCut mesh mask u g) : g.axis.1*g.axis.1 + g.axis.2*g.axis.2 ≤ 256 := by
  obtain ⟨X,L,U,t',B,Fb,p',u',lf,S,nb,x,y,lam,sl,sr,_unf,_err,_tiny,_fb,_gap,
    _nd,_ns,_cyc,_sym,_hx,_hy,_xy,_glue,_compat,_nonzero,a,_fl,_fr,_ne,_pl,_pr,
    _la,_lb,_ra,_rb,_va,_vb,_wa,_wb,_l0,_l1,_lmax,_ol,_orr,_l₂,_l₃,_r₂,_r₃,eq,_⟩ := cut
  subst g
  change _ < 32 at a
  exact Rat.le_trans (Rat.le_of_lt a) (by decide +kernel)

variable {d t test lab p q L}

theorem top (fine : Chain.Precision d p q L) {mask : List Bool}
    (cut : Top (mesh:=mesh) d p q mask) :
    RootSources.Top mesh mask (radius 600) (Chain.unit d) ((h d:Rat)*Chain.unit d) := by
  obtain ⟨g,outer,atCut,root,perm,proj,curv,bound⟩ := cut
  refine ⟨g,outer,Chain.error d L,atCut,root,perm,proj,Chain.error_small _,?_,bound⟩
  rw [curv]
  exact Chain.first_lower _ fine

theorem side (fine : Chain.Precision d p q L) {mask : List Bool}
    {B root : Nat} {owns : Point d → Prop}
    (cut : Side d t test lab p q mask B root owns) :
    RootSources.Side mesh mask (radius 600) (Chain.unit d) B
      (mass (PlanFor d t test).all (w d) owns) root (owned lab owns) := by
  classical
  obtain ⟨g,outer,atCut,root,perm,proj,agree,bound⟩ := cut
  have estimates := Chain.subset d t test fine owns (fun v => g.κ (lab.num v))
    (fun v h x => (agree _ h x).1)
  refine ⟨g,outer,Chain.error d L,radius q,atCut,root,perm,proj,
    Chain.error_small _,radius_nonneg _,(Chain.accumulated d fine).2,
    axis_bound atCut,?_,?_,?_,?_,bound⟩
  · intro i hi
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hv,yes⟩ := List.mem_filter.mp mem
    rw [(agree v hv (of_decide_eq_true yes)).1]
    exact Rat.le_of_lt (Chain.pointwise d fine.two fine.fine (by have := fine.scale; omega)
      v (Chain.listed d t test hv)).1
  · intro i hi
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hv,yes⟩ := List.mem_filter.mp mem
    unfold dx dy
    rw [(agree v hv (of_decide_eq_true yes)).2]
    exact Chain.distance d fine v
  · rw [owned,List.map_map]
    exact estimates.1
  · rw [owned,List.map_map]
    exact estimates.2.2

structure Data {ι : Type} {m : Nat} {mesh : Mesh} {F : Frame mesh}
    (d : Problem ι) (t : Labels d m) (test : Masks.Mask m → Bool)
    (lab : Numbering (body d t test) F) (p q L : Nat) : Prop where
  fine : Chain.Precision d p q L
  third : ∀ a : Masks.Mask m, RouteValid mesh (hinges a) (traversal mesh (hinges a)) →
    F.Locked (hinges a) → Reach (ThirdRoot.graph F (hinges a)) 3 2 →
    Top (mesh:=mesh) d p q (hinges a)
  left : ∀ a : Masks.Mask m, RouteValid mesh (hinges a) (traversal mesh (hinges a)) →
    F.Locked (hinges a) → F.index.kept (hinges a) 2 3 →
    T d+h d < mass (PlanFor d t test).all (w d) ((PlanFor d t test).side a) →
    Side d t test lab p q (hinges a) (T d+h d) 0 ((PlanFor d t test).side a)
  right : ∀ a : Masks.Mask m, RouteValid mesh (hinges a) (traversal mesh (hinges a)) →
    F.Locked (hinges a) → F.index.kept (hinges a) 2 3 →
    2*T d+h d < mass (PlanFor d t test).all (w d)
      (fun v => Reach ((PlanFor d t test).edges a) v .right) →
    Side d t test lab p q (hinges a) (2*T d+h d) 1
      (fun v => Reach ((PlanFor d t test).edges a) v .right)

theorem Data.bind {d : Problem ι} {t : Labels d m} {test : Masks.Mask m → Bool}
    {lab : Numbering (body d t test) F} {p q L : Nat} (a : Data d t test lab p q L) :
    RootSources.Data lab (T d) (h d) (radius 600) :=
  ⟨radius_pos _,fun x r u b => top a.fine (a.third x r u b),
    fun x r u e b => side a.fine (a.left x r u e b),
    fun x r u e b => side a.fine (a.right x r u e b)⟩

end Bridge.ChainRoots
