import Bridge.ChainPositive
import Bridge.ChainHolonomy
import Bridge.ChainRoots

namespace Bridge.Chain.Holonomy
open ConvexUnfolding TriangleSemantics PlaneRigidity RationalTreeDevelopment
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib.Hol
open ConvexUnfolding.RationalArea (Q3)
open Lean.Grind

private theorem edge_length (a b c : Point Rat) (nd : orient a b c ≠ 0) :
    sq (sub b a) ≠ 0 ∧ sq (sub c a) ≠ 0 ∧ sq (sub c b) ≠ 0 := by
  simp only [Ne,sq_zero_iff,sub,zero,Prod.mk.injEq,orient] at nd ⊢
  grind only

theorem corner_length (pt : Nat → Q3) (id : Nat → Fin 3 → Nat)
    (i : Nat) (nd : Nondegenerate (tri pt id i))
    (k l : Fin 3) (ne : k ≠ l) :
    sq (sub (pos pt (id i l)) (pos pt (id i k))) ≠ 0 := by
  have rev (a b : Point Rat) (h : sq (sub b a) ≠ 0) : sq (sub a b) ≠ 0 := by
    simp only [Ne,sq_zero_iff,sub,zero,Prod.mk.injEq] at h ⊢
    grind only
  obtain ⟨ab,ac,bc⟩ := edge_length (pos pt (id i 0)) (pos pt (id i 1)) (pos pt (id i 2)) nd
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have hl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases hk with rfl|rfl|rfl <;> rcases hl with rfl|rfl|rfl <;>
    first | contradiction | assumption | exact rev _ _ ab | exact rev _ _ ac | exact rev _ _ bc

private theorem zip_back (v : Nat) (ls rs : List Nat) (le : ls.length = rs.length) (h : v ∈ rs) :
    ∃ w ∈ ls, (w,v) ∈ ls.zip rs := by
  induction ls generalizing rs with
  | nil => cases rs <;> simp at le h
  | cons w ls ih =>
    cases rs with
    | nil => contradiction
    | cons t rs =>
      rcases List.mem_cons.mp h with rfl|hr
      · exact ⟨w,by simp,by simp⟩
      · obtain ⟨x,hx,e⟩ := ih rs (by simpa using le) hr
        exact ⟨x,List.mem_cons_of_mem _ hx,List.mem_cons_of_mem _ e⟩

private theorem previous (lf : Nat → Nat → Nat) (v : Nat) (ns : List Nat)
    (cyc : Cyclic lf v ns) (w : Nat) (hw : w ∈ ns) :
    ∃ r ∈ ns, lf w v = lf v r := by
  have h : w ∈ rot1 ns := by
    cases ns <;> simp [rot1] at hw ⊢ <;> grind only
  obtain ⟨r,hr,e⟩ := zip_back w ns _ (rot1_length ns).symm h
  exact ⟨r,hr,cyc (r,w) e⟩

variable (pt : Nat → Q3) (id : Nat → Fin 3 → Nat)
  (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat)

def adjacent (v w : Nat) (i : Nat) := ∃ k l, k ≠ l ∧ id i k = v ∧ id i l = w

theorem on_star (v : Nat) (ns : List Nat) (cyc : Cyclic lf v ns)
    (positive : Patch.positive (ring pt id lf v ns))
    (lookup : ∀ w ∈ ns, adjacent id v w (lf v w) ∧ adjacent id v w (lf w v))
    (hs : ∀ w ∈ ns, strain pt id u (lf v w)) :
    kap (pos pt) u lf v ns = Stars.value (ring pt id lf v ns) := by
  have nd (w : Nat) (hw : w ∈ ns) : Nondegenerate (tri pt id (lf v w)) :=
    Rat.ne_of_gt (positive _ (List.mem_map.mpr ⟨w,hw,rfl⟩))
  apply from_field _ _ _ _ _ _ cyc
  · intro w hw
    obtain ⟨k,l,ne,hk,hl⟩ := (lookup w hw).1
    have h := corner_length pt id _ (nd w hw) k l ne
    rwa [hk,hl] at h
  · intro w hw i hi
    rcases hi with rfl|rfl
    · obtain ⟨k,l,_,hk,hl⟩ := (lookup w hw).1
      exact ⟨nd w hw,hs w hw,k,l,hk,hl⟩
    · obtain ⟨k,l,_,hk,hl⟩ := (lookup w hw).2
      obtain ⟨r,hr,e⟩ := previous lf v ns cyc w hw
      exact ⟨e.symm ▸ nd r hr,e.symm ▸ hs r hr,k,l,hk,hl⟩

theorem at_source {ι : Type} (d : SingleCut.Problem ι) {p q L : Nat}
    (fine : Precision d p q L) (s : Padded.Point d) (mem : s ∈ Sequence.order d)
    (v : Nat) (ns : List Nat) (cyc : Cyclic lf v ns)
    (center : pt v = Patch.point d p q s)
    (faces : ring pt id lf v ns = Patch.star d p q s)
    (lookup : ∀ w ∈ ns, adjacent id v w (lf v w) ∧ adjacent id v w (lf w v))
    (hs : ∀ w ∈ ns, strain pt id u (lf v w)) :
    kap (pos pt) u lf v ns = κ d p q s ∧ pos pt v = Chain.pos d p s := by
  have good := Patch.positive_star d fine s mem
  rw [← faces] at good
  rw [on_star pt id u lf _ _ cyc good lookup hs,faces,Patch.curvature d fine s mem]
  exact ⟨rfl,by rw [pos,center,Patch.projection d fine s mem]⟩

end Bridge.Chain.Holonomy
