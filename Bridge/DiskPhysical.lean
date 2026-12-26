import Bridge.DiskLabels
import Bridge.ExteriorBits

namespace Bridge.DiskPhysical
open ConvexUnfolding.MaskAdapter (Mesh)
open ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionK.Saturation
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open Regions ExteriorFrame ExteriorRoute Column FlagEdges DiskPairs
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
variable {M : Mesh} {flags : List Bool} (p : Join M flags) (w : Nat × Nat)
abbrev disk := region p.face p.edge w

def num (t : Triangle) := p.face (w.1 + templateFaces.idxOf t)
def ends (e : Nat) := side (localPair w.1 ((labels p).idxOf e))

theorem index {i : Nat} (h : i < 2697) : (labels p).idxOf (p.edge i) = i := by
  have e := (unique p).idxOf_getElem i (by simpa [labels] using h)
  unfold labels at e
  rw [List.getElem_map,List.getElem_range] at e
  exact e

theorem inner {i : Nat} (h : i ∈ windowIds w) :
    i < 2697 ∧ portLabel (readPair CELit i) = false ∧
    w.1 ≤ (readPair CILit i).1 ∧ w.1 ≤ (readPair CILit i).2 := by
  obtain ⟨bound,ok⟩ := List.mem_filter.mp h
  simp only [Bool.and_eq_true, Bool.not_eq_true',inWindow,decide_eq_true_eq] at ok
  exact ⟨List.mem_range.mp bound,ok.1.1,ok.1.2.1,ok.2.1⟩

theorem ends_eq {i : Nat} (h : i ∈ windowIds w) :
    ends p w (p.edge i) = side (localPair w.1 i) := by
  rw [ends,index p (inner w h).1]

variable (guard : w ∈ guardWindows)
include guard

theorem sides : ((disk p w).edges.map (ends p w)).Perm (pairs.map side) := by
  change (((windowIds w).map p.edge).map _).Perm _
  rw [List.map_map]
  have eq := (DiskPairs.all w guard).map side
  rw [List.map_map] at eq
  exact (List.Perm.of_eq (List.map_congr_left (fun _ h => ends_eq p w h))).trans eq

theorem row (e : Nat) (he : e ∈ (disk p w).edges) :
    ∃ f g, f ∈ templateFaces ∧ g ∈ templateFaces ∧ f ≠ g ∧
      num p w f = first M e ∧ num p w g = second M e ∧ (ends p w e).1 < (ends p w e).2 ∧
      corner f (ends p w e).1 ∧ corner f (ends p w e).2 ∧
      corner g (ends p w e).1 ∧ corner g (ends p w e).2 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  have mem := (DiskPairs.all w guard).subset (List.mem_map_of_mem hi)
  obtain ⟨f,g,ne,a,b,lt,fx,fy,gx,gy⟩ := DiskPairs.row mem
  obtain ⟨bd,np,l,r⟩ := inner w hi
  have u : num p w (tri (localPair w.1 i).1) = p.face (readPair CILit i).1 := by
    rw [num,a]; exact congrArg p.face (Nat.add_sub_of_le l)
  have v : num p w (tri (localPair w.1 i).2) = p.face (readPair CILit i).2 := by
    rw [num,b]; exact congrArg p.face (Nat.add_sub_of_le r)
  rw [ends_eq p w hi]
  rcases p.check i bd np with ⟨m,n⟩ | ⟨m,n⟩
  · exact ⟨_,_,f,g,ne,u.trans m.symm,v.trans n.symm,lt,fx,fy,gx,gy⟩
  · exact ⟨_,_,g,f,Ne.symm ne,v.trans m.symm,u.trans n.symm,lt,gx,gy,fx,fy⟩

theorem label {f g : Triangle} {x y : Nat} (hf : f ∈ templateFaces) (hg : g ∈ templateFaces)
    (diff : f ≠ g) (ne : x ≠ y)
    (fx : corner f x) (fy : corner f y) (gx : corner g x) (gy : corner g y) :
    ∃ e ∈ (disk p w).edges, Hinge.Pair (ends p w e).1 (ends p w e).2 x y ∧
      Hinge.Pair (first M e) (second M e) (num p w f) (num p w g) := by
  have hit := (sides p w guard).symm.subset (DiskPairs.complete hf hg diff ne fx fy gx gy)
  obtain ⟨e,he,key⟩ := List.mem_map.mp hit
  obtain ⟨t,u,ht,hu,tu,a,b,lt,tx,ty,ux,uy⟩ := row p w guard e he
  have pair := pair_iff.mpr ((sorted_eq lt).trans key)
  have id : Hinge.Pair t u f g := by
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact identify hf hg ht hu diff tu ne fx fy gx gy tx ty ux uy
    · exact identify hf hg ht hu diff tu ne fx fy gx gy ty tx uy ux
  refine ⟨e,he,pair,?_⟩
  rw [← a,← b]
  rcases id with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

theorem inj {e j : Nat} (he : e ∈ (disk p w).edges) (hj : j ∈ (disk p w).edges)
    (eq : Hinge.Pair (ends p w e).1 (ends p w e).2 (ends p w j).1 (ends p w j).2) : e = j := by
  obtain ⟨_,_,_,_,_,_,_,a,_⟩ := row p w guard _ he
  obtain ⟨_,_,_,_,_,_,_,b,_⟩ := row p w guard _ hj
  have k := pair_iff.mp eq
  rw [sorted_eq a,sorted_eq b] at k
  exact mapped_inj ((sides p w guard).symm.nodup once) he hj k

end Bridge.DiskPhysical
