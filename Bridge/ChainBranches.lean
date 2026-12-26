import Bridge.ChainBoundaries

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter SectionI.H1Cert
open Patch ColumnFaces SingleCut
open Classical

noncomputable section
variable {ι : Type} {d : Problem ι} {m : Nat} {D : BinaryTarget.Data} {M : Mesh}
    (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (rows : Padded.Labels d m) (test : Masks.Mask m → Bool)

abbrev frameOf := ExteriorFrame.frame reg.join
abbrev forest (mask : List Bool) := ThirdRoot.graph (frameOf reg) mask

def load (mask : List Bool) (c : Nat) (v : Padded.Point d) :=
  Reach (forest reg mask) (Sequence.num d v) c

def branch (mask : List Bool) (c : Nat) : List Nat :=
  ((Padded.body d rows test).all.filter (fun v => decide (load reg mask c v))).map (Sequence.num d)

theorem branch_mem (mask : List Bool) (c v : Nat) :
    v ∈ branch reg rows test mask c ↔ Here d v ∧ Reach (forest reg mask) v c := by
  constructor
  · intro h
    obtain ⟨s,hit,rfl⟩ := List.mem_map.mp h
    obtain ⟨mem,owns⟩ := List.mem_filter.mp hit
    exact ⟨⟨s,listed d rows test mem,rfl⟩,of_decide_eq_true owns⟩
  · rintro ⟨⟨s,mem,rfl⟩,owns⟩
    have hit : s ∈ (Padded.body d rows test).all := by
      rw [Padded.listed]
      exact (Sequence.order_perm d).mem_iff.mp mem
    exact List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨hit,decide_eq_true owns⟩,rfl⟩

theorem branch_simple (mask : List Bool) (c : Nat) :
    (branch reg rows test mask c).Nodup := by
  have nd : (Padded.body d rows test).all.Nodup := by
    rw [Padded.listed]
    exact (Sequence.order_perm d).nodup_iff.mp (List.nodup_cons.mp
      (List.nodup_cons.mp (Sequence.full d)).2).2
  exact (nd.filter _).map _ (fun _ _ ne eq => ne (Sequence.inject d eq))

theorem branch_third {mask : List Bool} (yes : Reach (forest reg mask) 3 2) :
    3 ∈ branch reg rows test mask 2 :=
  (branch_mem reg rows test _ _ _).mpr ⟨⟨.first,List.mem_cons_self,Sequence.first d⟩,yes⟩

theorem branch_sides (edges : Sequence.Matches d rows (frameOf reg)) (a : Masks.Mask m)
    (route : RouteValid M (hinges a) (traversal M (hinges a)))
    (locked : (frameOf reg).Locked (hinges a)) (top : reg.full.kept (hinges a) 2 3) :
    let b := Padded.body d rows test
    let lab := Sequence.numbering d rows (frameOf reg) test (Sequence.frame_size d _ rfl) edges
    branch reg rows test (hinges a) 0 = RootSources.owned lab (b.side a) ∧
    branch reg rows test (hinges a) 1 = RootSources.owned lab
      (fun v => Reach (b.edges a) v b.right) := by
  intro b lab
  let graph := lab.chart ((hingeCount a).symm.trans route.1) locked top
  have left : load reg (hinges a) 0 = b.side a := by
    funext v
    apply propext
    change Reach (forest reg (hinges a)) (Sequence.num d v) 0 ↔ _
    rw [← lab.left]
    exact (graph.paths v b.left).symm
  have right : load reg (hinges a) 1 = fun v => Reach (b.edges a) v b.right := by
    funext v
    apply propext
    change Reach (forest reg (hinges a)) (Sequence.num d v) 1 ↔ _
    rw [← lab.right]
    exact (graph.paths v b.right).symm
  simp only [branch,left,right,RootSources.owned]
  exact ⟨rfl,rfl⟩

theorem kept_at_boundary {mask : List Bool} {c v w : Nat} {p q L : Nat} {t : Table}
    (fine : Precision d p q L) (mem : v ∈ branch reg rows test mask c)
    (side : w ∈ ns d p q t v) (outside : w ∉ branch reg rows test mask c)
    (other : w ≠ c) (hc : c < 3) (locked : (frameOf reg).Locked mask) :
    reg.full.kept mask v w := by
  obtain ⟨hv,path⟩ := (branch_mem reg rows test _ _ _).mp mem
  obtain ⟨ne,f,hf,g,hg,diff,a,b,_⟩ := link fine hv side
  obtain ⟨x,y⟩ := endpoints a
  obtain ⟨y',x'⟩ := endpoints b
  have inter : Dual.IntEdge Column.corner (Column.build (Sequence.flags d)).faces v w :=
    ⟨ne,f,g,(face_iff _ _).mp hf,(face_iff _ _).mp hg,diff,x,y,x',y'⟩
  apply Classical.byContradiction
  intro off
  have walk : Reach (forest reg mask) w c :=
    .step ⟨Dual.ie_symm inter,fun h => off (reg.full.sym _ _ _ h)⟩ path
  have upper := (coherent _).below f ((face_iff _ _).mp hf) w y
  rw [Column.size] at upper
  by_cases low : 3 ≤ w
  · exact outside ((branch_mem reg rows test _ _ _).mpr
      ⟨here_iff.mpr ⟨low,by have := Sequence.flags_count d; omega⟩,walk⟩)
  · exact other ((Column.rooted _ (reg.full.sym mask) locked.conn locked.forest).separated
      w c (by omega) hc walk)

end
end Bridge.Chain.Cuts
