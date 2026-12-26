import Bridge.RowConnectivity
import ConvexUnfolding.Development.MaskTreeBridge

namespace Bridge.RowRoute
open ConvexUnfolding ConvexUnfolding.MaskAdapter
open RowConnectivity Regions

variable {M : Mesh} (F : Frame M) (outside : Fin M.edges.length → Bool)

def outer := F.other ++ F.guards.flatMap Block.edges ++ F.bases.flatMap Block.edges

theorem partition : (F.patch.edges ++ outer F).Perm (List.range M.edges.length) := by
  simpa only [outer,List.append_assoc] using F.partition

theorem external {e : Nat} (mem : e ∈ outer F) : e < M.edges.length ∧ e ∉ F.patch.edges := by
  have part := partition F
  have bound := List.mem_range.mp (part.subset (List.mem_append.mpr (.inr mem)))
  have disjoint := (List.nodup_append.mp (part.symm.nodup List.nodup_range)).2.2
  exact ⟨bound,fun h => disjoint e h e mem rfl⟩

theorem available {e : Nat} (bound : e < M.edges.length) (absent : e ∉ F.patch.edges) :
    e ∈ outer F :=
  (List.mem_append.mp ((partition F).symm.subset (List.mem_range.mpr bound))).resolve_left absent

def retained := live (hinges outside) (outer F)

def adj (x y : Nat) :=
  (x ∈ F.patch.faces ∧ y ∈ F.patch.faces) ∨
    Hinge.adj (first M) (second M) (retained F outside) x y

structure Exterior : Prop where
  count : (retained F outside).length = 1797
  connected : ∀ y, y < M.faces.length → SingleCut.Reach (adj F outside) 0 y

private theorem path {R : Nat → Nat → Prop} {x y : Nat} {h : List Bool}
    (p : SingleCut.Reach R x y)
    (step : ∀ a b, R a b → ConnectedDevelopment.Reach (Adjacent M h) a b) :
    ConnectedDevelopment.Reach (Adjacent M h) x y := by
  induction p with
  | refl => exact .refl
  | @step i j k head tail ih =>
    have start := step i j head
    clear head tail
    induction ih with
    | refl => exact start
    | step _ e sub => exact .step sub e

private theorem real_edge {h : List Bool} {es : List Nat}
    (bound : ∀ e ∈ es, e < M.edges.length) (x y : Nat)
    (e : Hinge.adj (first M) (second M) (live h es) x y) :
    ConnectedDevelopment.Reach (Adjacent M h) x y := by
  obtain ⟨k,mem,ends⟩ := e
  obtain ⟨inList,yes⟩ := List.mem_filter.mp mem
  exact .step .refl ⟨k,bound k inList,yes,ends.imp id And.symm⟩

variable {n : Nat} (I : SingleCut.Instance n) (shape : F.flags = Sequence.flags I.problem)
    (seats : SingleCut.Column.Seats (Sum (Fin n) Bool))
    (switches : SingleCut.Column.Switches (SingleCut.Slots.Item I.problem.cnf))

theorem fixed {e : Nat} (mem : e ∈ outer F) :
    (word F outside I shape seats switches).getD e false = (hinges outside).getD e false := by
  obtain ⟨bound,out⟩ := external F mem
  let i : Fin M.edges.length := ⟨e,bound⟩
  change (hinges _).getD i.val false = (hinges outside).getD i.val false
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,hingeAt,hingeAt]
  have eq : RowOwnership.mask F outside I shape seats switches i = outside i := by
    change (RowsFromFrame.classify I.problem F outside i).selected seats switches = _
    rw [RowsFromFrame.exterior _ _ _ out]
    rfl
  rw [eq]

theorem fixed_list : live (word F outside I shape seats switches) (outer F) = retained F outside :=
  List.filter_congr (fun _ he => fixed F outside I shape seats switches he)

theorem total : (word F outside I shape seats switches).count true =
    2 * F.N + (retained F outside).length := by
  rw [F.count _ (hingeCount _),RowConnectivity.count,← fixed_list F outside I shape seats switches,
    ← Block.sum,← Block.sum]
  simp only [outer,live,List.filter_append,List.length_append,word]
  omega

theorem connected_iff :
    MaskConnected M (word F outside I shape seats switches) ↔
    ∀ y, y < M.faces.length → SingleCut.Reach (adj F outside) 0 y := by
  constructor
  · intro conn y hy
    have p := conn y hy
    clear hy
    induction p with
    | refl => exact .refl _
    | @step i k _ edge ih =>
      apply ih.trans
      apply SingleCut.Reach.single
      obtain ⟨e,bound,yes,ends⟩ := edge
      by_cases mem : e ∈ F.patch.edges
      · obtain ⟨a,b⟩ := F.index.inside e mem
        change (first M e = i ∧ second M e = k) ∨ (second M e = i ∧ first M e = k) at ends
        rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact .inl ⟨a,b⟩
        · exact .inl ⟨b,a⟩
      · apply Or.inr
        have ext := available F bound mem
        rw [fixed F outside I shape seats switches ext] at yes
        exact ⟨e,List.mem_filter.mpr ⟨ext,yes⟩,ends.imp id And.symm⟩
  · intro conn y hy
    apply path (conn y hy)
    rintro i k (⟨hi,hk⟩|outsideEdge)
    · have inside := joined F outside I shape seats switches i hi k hk
      exact path inside (real_edge (fun _ he => F.label (F.patch_sub.subset he)))
    · rw [← fixed_list F outside I shape seats switches] at outsideEdge
      exact real_edge (fun _ he => (external F he).1) i k outsideEdge

theorem iff_exterior (mesh : MeshValid M) :
    RouteValid M (word F outside I shape seats switches)
        (traversal M (word F outside I shape seats switches)) ↔ Exterior F outside := by
  have size := total F outside I shape seats switches
  have faces := F.face_count
  constructor
  · intro route
    have eq := route.2.2.2.2.2.1
    exact ⟨by omega,(connected_iff F outside I shape seats switches).mp (route_connected _ _ _ route)⟩
  · intro ext
    exact traversal_valid_of_connected _ _ mesh (hingeCount _)
      ((connected_iff F outside I shape seats switches).mpr ext.connected)
      (by have := ext.count; omega)

theorem from_seed (mesh : MeshValid M)
    (first : SingleCut.Column.Seats (Sum (Fin n) Bool))
    (bits : SingleCut.Column.Switches (SingleCut.Slots.Item I.problem.cnf))
    (seed : RouteValid M (word F outside I shape first bits)
      (traversal M (word F outside I shape first bits))) :
    RouteValid M (word F outside I shape seats switches)
      (traversal M (word F outside I shape seats switches)) :=
  (iff_exterior F outside I shape seats switches mesh).mpr
    ((iff_exterior F outside I shape first bits mesh).mp seed)

end Bridge.RowRoute
