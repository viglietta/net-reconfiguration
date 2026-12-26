import Bridge.LocalView
import ConvexUnfolding.Development.ConnectedDevelopment

namespace Bridge.Disk
open ConvexUnfolding MaskAdapter SectionI.H1Cert

def Link {M : Mesh} {b : Block} (c : Obstruction.Copy M b) (h : List Bool) (i j : Nat) : Prop :=
  i < templateFaces.length ∧ j < templateFaces.length ∧
  Hinge.adj (Regions.first M) (Regions.second M) (Regions.live h b.edges)
    (c.num (LocalView.guardFace i)) (c.num (LocalView.guardFace j))

variable {M : Mesh} {b : Block}

private theorem local_index (c : Obstruction.Copy M b) (f : Nat) (hf : f ∈ b.faces) :
    ∃ i, i < templateFaces.length ∧ c.num (LocalView.guardFace i) = f := by
  obtain ⟨t,ht,eq⟩ := (c.cover f).mp hf
  obtain ⟨i,hi,hi'⟩ := List.mem_iff_getElem.mp ht
  refine ⟨i,hi,?_⟩
  rw [LocalView.guardFace, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some, hi', eq]

private theorem return_path (c : Obstruction.Copy M b) (h : List Bool) {x y : Nat}
    (p : SingleCut.Reach
      (Hinge.adj (Regions.first M) (Regions.second M) (Regions.live h b.edges)) x y)
    (base : c.num (LocalView.guardFace 0) = y)
    (j : Nat) (hj : j < templateFaces.length) (here : c.num (LocalView.guardFace j) = x) :
    ConnectedDevelopment.Reach (Link c h) 0 j := by
  induction p generalizing j with
  | refl =>
    have h0 : 0 < templateFaces.length := by omega
    have eq := c.inj _ _ (LocalView.guard_mem j hj) (LocalView.guard_mem 0 h0)
      (here.trans base.symm)
    rw [LocalView.guard_inj j 0 hj h0 eq]
    exact .refl
  | @step x y z edge _ ih =>
    obtain ⟨e,he,dir⟩ := edge
    have inside := c.inside e (List.mem_filter.mp he).1
    have hy : y ∈ b.faces := by
      rcases dir with ⟨_,hy⟩ | ⟨hy,_⟩
      · exact hy ▸ inside.2
      · exact hy ▸ inside.1
    obtain ⟨i,hi,back⟩ := local_index c y hy
    refine .step (ih base i hi back) ⟨hi,hj,e,he,?_⟩
    rw [back,here]
    exact dir.symm

theorem reachable (c : Obstruction.Copy M b) (h : List Bool) (conn : b.Joined M h)
    (j : Nat) (hj : j < templateFaces.length) :
    ConnectedDevelopment.Reach (Link c h) 0 j := by
  have mem (i : Nat) (hi : i < templateFaces.length) : c.num (LocalView.guardFace i) ∈ b.faces :=
    (c.cover _).mpr ⟨_, LocalView.guard_mem i hi, rfl⟩
  exact return_path c h (conn _ (mem j hj) _ (mem 0 (by omega))) rfl j hj rfl

end Bridge.Disk
