import Bridge.RowOwnership
import Bridge.LinkConnectivity

namespace Bridge.RowConnectivity
open SingleCut Spokes Plan RowSchedule RowsFromFrame LinkConnectivity
open ConvexUnfolding.MaskAdapter (Mesh)
open ConvexUnfolding.SectionI.H1Cert
noncomputable section

variable {ι J : Type} {s : Nat} (a : SingleCut.Column.Seats ι) (j : SingleCut.Column.Switches J)

def on (r : Row ι J s) := r.selected a j = false

private theorem batch_step (u : Spine ι J s) (v : Stage ι J s) :
    Batches (on a j) (v.rows u) := by
  cases v with
  | pad i => exact .next (.inr (.inl ⟨rfl,by change true ≠ false; decide,rfl⟩)) .empty
  | last => exact .next (.inr (.inl ⟨rfl,by change true ≠ false; decide,rfl⟩)) .empty
  | item k =>
    refine .next ?_ .empty
    cases eq : j k <;> simp [Two,on,Row.selected,Row.index,bit,eq,Row.mark]
  | pair l =>
    refine .next ?_ (.next ?_ (.next ?_ .empty))
    all_goals cases eq : a l <;> simp [Two,on,Row.selected,Row.index,bit,setting,eq,Row.mark]

private theorem batch_run (u : Spine ι J s) (gs : List (Stage ι J s)) :
    Batches (on a j) (run u gs) := by
  induction gs generalizing u with
  | nil => exact .empty
  | cons v gs ih => exact (batch_step a j u v).append (ih v.tip)

theorem ordered (d : Problem ι) (switches : SingleCut.Column.Switches (Slots.Item d.cnf)) :
    Batches (on a switches) (rows d) := by
  apply Batches.next _ (batch_run a switches _ (steps d))
  exact .inl ⟨by change true ≠ false; decide,rfl,rfl⟩

variable {M : Mesh} (F : Frame M) (h : List Bool)

private theorem held (e : Nat) (he : e ∈ F.patch.edges) :
    Keep (F.index.kept h) (FlagEdges.endpoints F e) ↔ h.getD e false = true := by
  let p := FlagEdges.endpoints F e
  have eq : FlagEdges.sorted p.1 p.2 = p := by
    simp only [p,FlagEdges.endpoints,FlagEdges.sorted,Prod.mk.injEq]
    omega
  constructor
  · rintro ⟨k,mem,yes,pair⟩
    have same := FlagEdges.unique F mem he ((FlagEdges.pair_iff.mp pair).trans eq)
    exact same ▸ yes
  · exact fun yes => ⟨e,he,yes,FlagEdges.pair_iff.mpr eq.symm⟩

theorem count_of_batches
    (all : Batches (Keep (F.index.kept h)) (InsertedEdges.edges F.flags)) :
    F.patch.size h = 2 * F.N := by
  classical
  let f := fun e => decide (Keep (F.index.kept h) e)
  have eq := all.total f (by intro x; simp [f])
  rw [← ((FlagEdges.permutation F).filter f).length_eq,
    List.filter_map,List.length_map,InsertedEdges.length] at eq
  have actual : F.patch.edges.filter (f ∘ FlagEdges.endpoints F) =
      Regions.live h F.patch.edges := by
    apply List.filter_congr
    intro e he
    simp [f,held F h e he]
  rw [actual] at eq
  unfold Block.size Frame.N
  omega

theorem joined_of_conn (conn : Dual.Conn Bridge.Column.corner (F.index.kept h)
    (Bridge.Column.build F.flags).faces) : F.patch.Joined M h := by
  intro x hx y hy
  obtain ⟨f,hf,rfl⟩ := (F.index.cover _).mp hx
  obtain ⟨g,hg,rfl⟩ := (F.index.cover _).mp hy
  let i := F.index.index h
  have path := conn _ _ hf hg
  clear hf hg hx hy
  induction path with
  | refl => exact .refl _
  | @tail k l _ step ih =>
    obtain ⟨hk,hl,ne,u,v,uv,ku,kv,lu,lv,kept⟩ := step
    obtain ⟨e,mem,_,pair⟩ := i.label _ _ u v hk hl ne uv ku kv lu lv kept
    exact ih.trans (.single ⟨e,mem,pair⟩)

variable {n : Nat} (outside : Fin M.edges.length → Bool)
    (I : Instance n) (shape : F.flags = Sequence.flags I.problem)
    (seats : SingleCut.Column.Seats (Sum (Fin n) Bool))
    (switches : SingleCut.Column.Switches (Slots.Item I.problem.cnf))

abbrev word := hinges (RowOwnership.mask F outside I shape seats switches)

theorem batches : Batches (Keep (F.index.kept (word F outside I shape seats switches)))
    (InsertedEdges.edges F.flags) := by
  have eq : InsertedEdges.edges F.flags = (rows I.problem).map (key I.problem) :=
    (congrArg InsertedEdges.edges shape).trans (keys I.problem).symm
  rw [eq]
  apply Batches.transfer _ _ (ordered seats I.problem switches)
  intro r hr
  obtain ⟨e,he,er⟩ := placed I.problem F outside shape hr
  have keyEq := (internal I.problem F outside shape he).2
  rw [er] at keyEq
  rw [keyEq,held F _ _ he]
  unfold word
  rw [List.getD_eq_getElem?_getD,hingeAt]
  change (!((classify I.problem F outside e).selected seats switches)) = true ↔
    r.selected seats switches = false
  rw [er]
  simp

theorem count : F.patch.size (word F outside I shape seats switches) = 2 * F.N :=
  count_of_batches F _ (batches F outside I shape seats switches)

theorem joined : F.patch.Joined M (word F outside I shape seats switches) :=
  joined_of_conn F _ (LinkConnectivity.connected _ (batches F outside I shape seats switches))

end
end Bridge.RowConnectivity
