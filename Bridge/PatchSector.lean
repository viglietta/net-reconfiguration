import Bridge.PatchMarked

namespace Bridge.Forward.Fan
open ConvexUnfolding MaskAdapter SectionI.Strong PairClasses
open SingleCut Chain.Cuts ColumnFaces ColumnStars
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 400000

variable {D : BinaryTarget.Data} {M : Mesh} {mask fs : List Bool}
    {x y : Column.Triangle} {a z b v : Nat}
    (reg : RegisteredPatch.Body D M fs id)

theorem across {ts : List Column.Triangle} (star : Star fs v ts)
    (hx : x ∈ ts) (hy : y ∈ ts)
    (ne : v ≠ a) (live : reg.full.kept mask v a ∨ reg.full.kept mask a v)
    (cx : Column.corner x a) (cy : Column.corner y a) : Same D M mask v x y := by
  obtain ⟨fx,dx⟩ := (star _).mpr hx
  obtain ⟨fy,dy⟩ := (star _).mpr hy
  exact step reg fx fy ne (live.elim id (reg.full.sym _ _ _)) dx cx dy cy

theorem triangle {ts : List Column.Triangle} (_star : Star fs v ts)
    {f g h : Column.Triangle} (list : ts = [f,g,h])
    (fg : Same D M mask v f g) (gh : Same D M mask v g h)
    (hx : x ∈ ts) (hy : y ∈ ts) : Same D M mask v x y := by
  have all (u : Column.Triangle) (m : u ∈ ts) : Same D M mask v u g := by
    rw [list] at m
    rcases List.mem_cons.mp m with rfl|m
    · exact fg
    rcases List.mem_cons.mp m with rfl|m
    · exact .refl _
    obtain rfl := List.mem_singleton.mp m
    exact gh.symm
  exact (all _ hx).trans (all _ hy).symm

theorem ordinary (h : Routing.At (reg.full.kept mask) fs) {pre t : List Bool}
    (e : false::fs = pre ++ false::false::t)
    (hx : x ∈ faces fs) (cx : Column.corner x (next pre))
    (hy : y ∈ faces fs) (cy : Column.corner y (next pre)) :
    Same D M mask (next pre) x y := by
  let P := prior pre
  let X := next pre
  let B := X+1
  have ord : 1 < P ∧ P < X := bounds pre
  have st := ColumnStars.plain e (a:=P) (z:=X) (b:=B) rfl rfl rfl
  obtain ⟨⟨left,first⟩,tail⟩ := Routing.plain h e
  let F := Same D M mask X
  have e14 : F (P,0,X) (1,P,X) := across reg st (by simp) (by simp)
    (a:=P) (by omega) (.inr first) (by simp [Column.corner]) (by simp [Column.corner])
  have e23 : F (X,0,B) (1,X,B) := across reg st (by simp) (by simp)
    (a:=B) (by omega) (.inl (Routing.link tail)) (by simp [Column.corner]) (by simp [Column.corner])
  have e12 : Same D M mask X (P,0,X) (X,0,B) := by
    rcases left with ⟨l,_⟩|⟨r,_⟩
    · exact across reg st (by simp) (by simp) (a:=0) (by omega)
        (.inr l) (by simp [Column.corner]) (by simp [Column.corner])
    · have e43 : F (1,P,X) (1,X,B) := across reg st (by simp) (by simp)
        (a:=1) (by omega) (.inr r) (by simp [Column.corner]) (by simp [Column.corner])
      exact Same.trans e14 (Same.trans e43 (Same.symm e23))
  have all (u : Column.Triangle) (mem : u ∈ faces fs) (c : Column.corner u X) :
      Same D M mask X (P,0,X) u := by
    have m := (st _).mp ⟨mem,c⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact .refl _
    · exact e12
    · exact e12.trans e23
    · exact e14
  exact (all _ hx cx).symm.trans (all _ hy cy)

theorem terminal (h : Routing.At (reg.full.kept mask) fs) {pre : List Bool}
    (e : false::fs = pre ++ [false])
    (hx : x ∈ faces fs) (cx : Column.corner x (next pre))
    (hy : y ∈ faces fs) (cy : Column.corner y (next pre)) :
    Same D M mask (next pre) x y := by
  let P := prior pre
  let X := next pre
  have ord : 1 < P ∧ P < X := bounds pre
  have st := ColumnStars.terminal e (a:=P) (z:=X) rfl rfl
  obtain ⟨⟨left,first⟩,_⟩ := Routing.plain h e
  have e13 : Same D M mask X (P,0,X) (1,P,X) := across reg st (by simp) (by simp)
    (a:=P) (by omega) (.inr first) (by simp [Column.corner]) (by simp [Column.corner])
  refine triangle st rfl ?_ ?_ ((st _).mp ⟨hx,cx⟩) ((st _).mp ⟨hy,cy⟩)
  · rcases left with ⟨l,_⟩|⟨r,_⟩
    · exact across reg st (by simp) (by simp) (a:=0) (by omega)
        (.inr l) (by simp [Column.corner]) (by simp [Column.corner])
    · exact e13.trans (across reg st (by simp) (by simp) (a:=1) (by omega)
        (.inr r) (by simp [Column.corner]) (by simp [Column.corner]))
  · rcases left with ⟨l,_⟩|⟨r,_⟩
    · exact (across reg st (x:=(0,1,X)) (y:=(P,0,X)) (by simp) (by simp) (a:=0) (by omega)
        (.inr l) (by simp [Column.corner]) (by simp [Column.corner])).trans e13
    · exact across reg st (by simp) (by simp) (a:=1) (by omega)
        (.inr r) (by simp [Column.corner]) (by simp [Column.corner])

theorem extra {u : Nat} (star : Star fs u [(0,z,u),(z,a,u),(a,0,u)])
    (ord : 1 < a ∧ a < z ∧ z < u)
    (via : Routing.Via (reg.full.kept mask a u) (reg.full.kept mask z u)
       (reg.full.kept mask 0 u))
    (hx : x ∈ faces fs) (cx : Column.corner x u)
    (hy : y ∈ faces fs) (cy : Column.corner y u) : Same D M mask u x y := by
  have e13 : Same D M mask u (0,z,u) (a,0,u) := across reg star (by simp) (by simp)
    (a:=0) (by omega) (.inr via.2) (by simp [Column.corner]) (by simp [Column.corner])
  refine triangle star rfl ?_ ?_ ((star _).mp ⟨hx,cx⟩) ((star _).mp ⟨hy,cy⟩)
  · rcases via.1 with ⟨l,_⟩|⟨r,_⟩
    · exact e13.trans (across reg star (by simp) (by simp) (a:=a) (by omega)
        (.inr l) (by simp [Column.corner]) (by simp [Column.corner]))
    · exact across reg star (by simp) (by simp) (a:=z) (by omega)
        (.inr r) (by simp [Column.corner]) (by simp [Column.corner])
  · rcases via.1 with ⟨l,_⟩|⟨r,_⟩
    · exact across reg star (by simp) (by simp) (a:=a) (by omega)
        (.inr l) (by simp [Column.corner]) (by simp [Column.corner])
    · exact (across reg star (x:=(z,a,u)) (y:=(0,z,u)) (by simp) (by simp) (a:=z) (by omega)
        (.inr r) (by simp [Column.corner]) (by simp [Column.corner])).trans e13

end
end Bridge.Forward.Fan
