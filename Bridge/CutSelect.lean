import Bridge.CutCount

namespace Bridge.Chain.Cuts.FanPath
open ConvexUnfolding MaskAdapter SectionI SectionI.Fib
open SectionH.CountingExterior.ExteriorMesh
open SingleCut Bridge.Crossings
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 15000
open SectionH.CountingExterior.ExteriorMeshData SectionK.Saturation
open ExteriorFrame
variable {ι : Type} {d : Problem ι} {D : BinaryTarget.Data} {M : Mesh}
    {mask : List Bool} (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
variable {c : Nat}

theorem covered_active (locked : (frameOf reg).Locked mask) (hc : c < 3)
    {i : Nat} (hi : i < 2697) (near : (E0 i).1 ∈ sites c ∨ (E0 i).2 ∈ sites c)
    (off : mask.getD (reg.join.edge i) false = false) : i ∈ active reg mask c := by
  rcases covers c hc i hi near with h|h
  · have on := locked.exterior (reg.join.edge i) (List.mem_map_of_mem h)
    rw [off] at on
    contradiction
  · exact (cuts_iff reg).mpr ⟨h,off⟩

theorem trivial_kernel (route : RouteValid M mask (traversal M mask))
    (locked : (frameOf reg).Locked mask) (hc : c < 3) :
    Trivial E0 (sites c) (active reg mask c) := by
  intro B supp agree
  have all := exterior_color reg route locked B (by
    intro i hi off
    by_cases near : (E0 i).1 ∈ sites c ∨ (E0 i).2 ∈ sites c
    · exact agree i (covered_active reg locked hc hi near off)
    · rw [supp _ (fun h => near (.inl h)), supp _ (fun h => near (.inr h))])
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha : a ∈ sites c
    · obtain ⟨i,hi,b,pair,lt⟩ := lower_edge hc ha
      have eq := all i hi
      have same : B a = B b := by
        rcases pair with ⟨l,r⟩ | ⟨l,r⟩ <;> rw [l,r] at eq
        · exact eq
        · exact eq.symm
      rw [same]
      rcases lt with l|⟨l,n⟩
      · exact ih b l
      · apply supp
        intro h
        have m := nodes hc b h
        unfold node at m
        omega
    · exact supp a ha

theorem selections : Selections reg := by
  intro mask route locked c hc
  obtain ⟨B,supp,on,lead⟩ := seed reg locked hc
  obtain ⟨nd,len,_⟩ := site_info c hc
  obtain ⟨i,hi,e,A,sa,ca,ea⟩ := Crossings.pivot nd
    (len.trans (counts reg locked hc).1.symm) (trivial_kernel reg route locked hc) c B supp on
  obtain ⟨root,cand⟩ := lead i hi e
  let l := (sites c).filter A
  have mem (v : Nat) : v ∈ l ↔ A v = true := by
    simp only [l,List.mem_filter]
    refine ⟨And.right, fun h => ⟨?_,h⟩⟩
    exact Classical.byContradiction fun n => Bool.false_ne_true ((sa v n).symm.trans h)
  have out : (E0 i).2 ∉ l := by
    intro h
    have cross := ea i hi
    simp [entry,root,ca,(mem _).mp h] at cross
  refine ⟨(E0 i).2,l,⟨nd.filter _,(mem c).mpr ca,out,cand,?_,?_⟩,?_⟩
  · exact fun v hv => nodes hc v (List.mem_filter.mp hv).1
  · intro v hv
    have m := (List.mem_filter.mp hv).1
    simpa [sites,G4.isHelper,List.mem_range'_1] using m
  intro a ha b hb outB other
  have ha' := (List.mem_filter.mp ha).1
  obtain ⟨z,hz,pair⟩ := neighbor_edge hc ha' hb
  refine ⟨z,hz,pair,?_⟩
  cases off : mask.getD (reg.join.edge z) false with
  | true => rfl
  | false =>
  exfalso
  have near : (E0 z).1 ∈ sites c ∨ (E0 z).2 ∈ sites c := by
    rcases pair with ⟨u,_⟩|⟨_,u⟩ <;> simp [u,ha']
  have flip := ea z (covered_active reg locked hc hz near off)
  have zi : z = i := by
    apply Classical.byContradiction
    intro n
    rw [decide_eq_false n,entry_zero] at flip
    apply outB
    rw [mem]
    rcases pair with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] at flip
    · exact flip.symm.trans ((mem _).mp ha)
    · exact flip.trans ((mem _).mp ha)
  subst z
  rcases pair with ⟨u,v⟩|⟨u,_⟩
  · exact other ⟨u.symm.trans root,v.symm⟩
  · exact outB ((u.symm.trans root).symm ▸ (mem c).mpr ca)

end
end Bridge.Chain.Cuts.FanPath
