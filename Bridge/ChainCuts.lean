import Bridge.ChainStored

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity
open ConvexUnfolding.SectionI TheoremT Fib.CT Fib.RT Fib.Hol
open ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.RationalArea (Q3)
open ConvexUnfolding.SectionJ.Labels (labelOfData)
open Registered Patch Holonomy RootCut
open SingleCut

noncomputable section

structure Table where
  outside : Nat → Q3
  external : Nat → List Nat
  fallback : Nat → Nat → Nat
  V : Nat → Fin 3 → Point Rat

variable {ι : Type} (d : Problem ι) (D : BinaryTarget.Data) (M : Mesh)
  (mask : List Bool) (p q : Nat) (t : Table)

abbrev labs := labT (labelOfData D) M mask
abbrev addr := tree D M mask id
abbrev pt := positions d t.outside p q
abbrev ns := neighbors d p q t.external
abbrev lf := Patch.lookup (Sequence.flags d) (addr D M mask) t.fallback
abbrev vel := uOf (labs D M mask) t.V

def sample (S : List Nat) (x y : Nat) : Sample :=
  ⟨S,x,y,Holonomy.pos (pt d p q t),
    fun i => kap (Holonomy.pos (pt d p q t)) (vel D M mask t) (lf d D M mask t) i (ns d p q t i)⟩

def Local := ∀ f ∈ ColumnFaces.faces (Sequence.flags d),
  let i := addr D M mask f
  let names := labs D M mask
  let P := pt d p q t
  ∀ k l,
    2*dot (sub (Holonomy.pos P (names i l)) (Holonomy.pos P (names i k)))
      (sub (t.V i l) (t.V i k)) =
      ((P (names i l)).z-(P (names i k)).z)*((P (names i l)).z-(P (names i k)).z)

variable {d D M mask p q t} {L : Nat}
  (registered : RegisteredPatch.Body D M (Sequence.flags d) id)
  (route : RouteValid M mask (traversal M mask))
include registered route

theorem of_strain (Lay : Nat → Triangle Rat) (H : Nat → Fin 3 → Rat)
    (raw : FieldStrain (trF M mask) Lay H 0 t.V)
    (agree : ∀ f ∈ ColumnFaces.faces (Sequence.flags d), ∀ k,
      let i := addr D M mask f
      let z := pt d p q t (labs D M mask i k)
      corner (Lay i) k = Faces.xy z ∧ H i k = z.z) :
    Local d D M mask p q t := by
  intro f hf i names P k l
  have eq := raw i (source registered route f hf).1 k l
  have a : corner (Lay i) l = Faces.xy (P (names i l)) ∧ H i l = (P (names i l)).z := agree f hf l
  have b : corner (Lay i) k = Faces.xy (P (names i k)) ∧ H i k = (P (names i k)).z := agree f hf k
  rw [Rat.zero_mul,Rat.add_zero,a.1,b.1,a.2,b.2] at eq
  exact eq

theorem from_tree (s : Local d D M mask p q t) :
    Field (labs D M mask) (Sequence.flags d) (addr D M mask) (pt d p q t) (vel D M mask t) := by
  intro f hf k l
  let i := addr D M mask f
  let r := labs D M mask
  have hi : i < trF M mask := (source registered route f hf).1
  have actual (j : Fin 3) : label D M mask id i j = r i j :=
    label_exact_id registered.mesh route i hi j
  have hd : r i 0 ≠ r i 1 ∧ r i 1 ≠ r i 2 ∧ r i 0 ≠ r i 2 := by
    rw [← actual,← actual,← actual]
    exact names registered route f hf
  have recover (j : Fin 3) : ∃ k, r i k = ids f j := by
    obtain ⟨a,eq⟩ := represented registered route f hf j
    exact ⟨a,(actual a).symm.trans eq⟩
  obtain ⟨j,hj⟩ := recover k
  obtain ⟨b,hb⟩ := recover l
  have e : corners (Sequence.flags d) (addr D M mask) r i = ids f :=
    corners_face _ (Registered.distinct registered route) f hf
  rw [height,height]
  change 2*dot (sub (Holonomy.pos _ (corners _ _ r i l)) (Holonomy.pos _ (corners _ _ r i k)))
    (sub (uOf r t.V i (corners _ _ r i l)) (uOf r t.V i (corners _ _ r i k))) =
      ((pt d p q t (corners _ _ r i l)).z-(pt d p q t (corners _ _ r i k)).z)*
      ((pt d p q t (corners _ _ r i l)).z-(pt d p q t (corners _ _ r i k)).z)
  rw [e,← hj,← hb,uOf_corner _ _ _ hd,uOf_corner _ _ _ hd]
  exact s f hf j b

theorem matched (fine : Precision d p q L) (s : Local d D M mask p q t)
    (S : List Nat) (x y : Nat) (v : Padded.Point d) (mem : v ∈ Sequence.order d) :
    let g := sample d D M mask p q t S x y
    let n := Sequence.num d v
    g.κ n = κ d p q v ∧ g.pos n = Chain.pos d p v :=
  (read_all (labs D M mask) t.fallback d t.outside (Registered.distinct registered route)
    fine t.external _ (from_tree registered route s) v mem).2.2

theorem top (fine : Precision d p q L) (s : Local d D M mask p q t)
    {S outer : List Nat} {y : Nat}
    (cut : AtCut M mask (unit d) (sample d D M mask p q t S 2 y))
    (perm : S.Perm (outer ++ [3]))
    (proj : 1/16 ≤ (sample d D M mask p q t S 2 y).proj 3)
    (budget : let g := sample d D M mask p q t S 2 y
              g.part outer ≤ ((Padded.h d:Rat)*unit d + unit d/64)*g.proj 3) :
    ChainRoots.Top (mesh:=M) d p q mask := by
  have h := (matched registered route fine s S 2 y .first List.mem_cons_self).1
  rw [Sequence.first] at h
  exact ⟨_,outer,cut,rfl,perm,proj,h,budget⟩

theorem side (fine : Precision d p q L) (s : Local d D M mask p q t)
    {m : Nat} (F : Frame M) (rows : Padded.Labels d m) (test : Masks.Mask m → Bool)
    (size : F.N = Padded.count d) (edges : Sequence.Matches d rows F)
    {S outer : List Nat} {x y B : Nat} {owns : Padded.Point d → Prop}
    (cut : AtCut M mask (unit d) (sample d D M mask p q t S x y))
    (perm : S.Perm (outer ++ RootSources.owned (Sequence.numbering d rows F test size edges) owns))
    (proj : 1/32 ≤ RootSources.dist (sample d D M mask p q t S x y))
    (budget : let g := sample d D M mask p q t S x y
              g.part outer ≤ ((B:Rat)*unit d + unit d/64)*RootSources.dist g) :
    ChainRoots.Side d rows test (Sequence.numbering d rows F test size edges) p q mask B x owns := by
  refine ⟨_,outer,cut,rfl,perm,proj,?_,budget⟩
  intro v hv _
  exact matched registered route fine s S x y v (Chain.listed d rows test hv)

end
end Bridge.Chain.Cuts
