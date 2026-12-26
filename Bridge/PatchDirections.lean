import Bridge.EmitDrawCases

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter SingleCut Spokes Plan RowSchedule RowsFromFrame
open LinkConnectivity InsertedEdges ColumnStars
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 14000

namespace Routing
variable {α β : Type}

def Via (a b c : Prop) := ((a ∧ ¬b) ∨ (b ∧ ¬a)) ∧ c

inductive Run (K : α → Prop) : Prop → List Bool → List α → Prop
  | done {prev} : Run K prev [] []
  | step {prev t a b c xs} : Via (K a) (K b) (K c) → Run K (K a) t xs →
      Run K prev (false::t) (a::b::c::xs)
  | fork {prev t a b c d e f xs} : Via (K a) (K b) (K c) → Via (K d) (K f) (K e) →
      (¬K d → prev) → (¬K f → K a) → Run K (K a) t xs →
      Run K prev (true::t) (a::b::c::d::e::f::xs)

private theorem transfer {K : α → Prop} {prev : Prop} {xs : List α} {flags : List Bool}
    (g : α → β) (J : β → Prop) (h : Run K prev flags xs)
    (iff : ∀ x ∈ xs, J (g x) ↔ K x) : Run J prev flags (xs.map g) := by
  induction h with
  | done => exact .done
  | @step prev t a b c xs via _ ih =>
    apply Run.step
    · rwa [iff _ (by simp),iff _ (by simp),iff _ (by simp)]
    · rw [iff a (by simp)]
      exact ih (fun x hx => iff x (by simp [hx]))
  | @fork prev t a b c d e f xs via tip upper lower _ ih =>
    apply Run.fork
    · rwa [iff _ (by simp),iff _ (by simp),iff _ (by simp)]
    · rwa [iff _ (by simp),iff _ (by simp),iff _ (by simp)]
    · rwa [iff _ (by simp)]
    · rwa [iff _ (by simp),iff _ (by simp)]
    · rw [iff a (by simp)]
      exact ih (fun x hx => iff x (by simp [hx]))

private theorem schedule {ι J : Type} {s : Nat} (a : SingleCut.Column.Seats ι)
    (j : SingleCut.Column.Switches J) (prev : Prop) (u : Spine ι J s)
    (gs : List (Stage ι J s)) : Run (RowConnectivity.on a j) prev
        (gs.flatMap Stage.flags) (run u gs) := by
  induction gs generalizing u prev with
  | nil => exact .done
  | cons g gs ih =>
    cases g with
    | pad i => exact .step ⟨.inl ⟨rfl,by change true ≠ false; decide⟩,rfl⟩ (ih _ _)
    | last => exact .step ⟨.inl ⟨rfl,by change true ≠ false; decide⟩,rfl⟩ (ih _ _)
    | item i =>
      refine .step ?_ (ih _ _)
      cases h : j i <;> simp [Via,RowConnectivity.on,Row.selected,Row.index,bit,h,Row.mark]
    | pair l =>
      refine .step ?_ (.fork ?_ ?_ ?_ ?_ (ih _ _))
      all_goals cases h : a l <;>
        simp [Via,RowConnectivity.on,Row.selected,Row.index,bit,setting,h,Row.mark]

private theorem held {M : Mesh} (F : Frame M) (h : List Bool)
    (e : Nat) (he : e ∈ F.patch.edges) :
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

theorem routed {n : Nat} {M : Mesh} (F : Frame M) (outside : Fin M.edges.length → Bool)
    (I : Instance n) (shape : F.flags = Sequence.flags I.problem)
    (a : SingleCut.Column.Seats (Sum (Fin n) Bool))
    (j : SingleCut.Column.Switches (Slots.Item I.problem.cnf)) :
    Run (Keep (F.index.kept (RowConnectivity.word F outside I shape a j))) True
      (false :: Sequence.flags I.problem) (edges (Sequence.flags I.problem)) := by
  have ord : Run (RowConnectivity.on a j) True (false::Sequence.flags I.problem)
      (rows I.problem) := by
    rw [← RowSchedule.flags]
    exact .step ⟨.inr ⟨rfl,by change true ≠ false; decide⟩,rfl⟩ (schedule a j _ _ _)
  rw [← keys I.problem]
  apply transfer _ _ ord
  intro r hr
  obtain ⟨e,he,er⟩ := placed I.problem F outside shape hr
  have keyEq := (internal I.problem F outside shape he).2
  rw [er] at keyEq
  rw [keyEq,held F _ _ he]
  unfold RowConnectivity.word
  rw [List.getD_eq_getElem?_getD,hingeAt]
  change (!((classify I.problem F outside e).selected a j)) = true ↔ r.selected a j = false
  rw [er]
  simp

variable {K : Nat → Nat → Prop}

private theorem suffix (pre post : List Bool) (p : Nat × Nat)
    {prev : Prop} (h : Run (Keep K) prev (pre ++ post) (series p.1 p.2 (pre ++ post))) :
    ∃ old : Prop, Run (Keep K) old post
      (series (pre.foldl advance p).1 (pre.foldl advance p).2 post) := by
  induction pre generalizing p prev with
  | nil => exact ⟨prev,h⟩
  | cons s t ih =>
    cases s with
    | false => cases h with | step _ hs => exact ih (advance p false) hs
    | true => cases h with | fork _ _ _ _ hs => exact ih (advance p true) hs

abbrev At (K : Nat → Nat → Prop) (fs : List Bool) := Run (Keep K) True (false::fs) (edges fs)

variable {fs pre t : List Bool}

theorem plain (h : At K fs) (e : false::fs = pre ++ false::t) :
    let a := prior pre
    let x := next pre
    Via (K 0 x) (K 1 x) (K a x) ∧ Run (Keep K) (K 0 x) t (series x (x+1) t) := by
  change Run (Keep K) True (false::fs) (series 2 3 (false::fs)) at h
  rw [e] at h
  obtain ⟨_,k⟩ := suffix pre _ (2,3) h
  cases k with | step via tail => exact ⟨via,tail⟩

theorem link {a x : Nat} {prev : Prop}
    (h : Run (Keep K) prev (false::t) (series a x (false::t))) : K a x := by
  cases h with | step via _ => exact via.2

theorem split (h : At K fs) (e : false::fs = pre ++ false::true::false::t) :
    let a := prior pre
    let x := next pre
    let z := x+1
    let y := z+1
    Via (K 0 x) (K 1 x) (K a x) ∧ Via (K 0 z) (K 1 z) (K x z) ∧
      Via (K x y) (K z y) (K 0 y) ∧ (¬ K x y → K 0 x) ∧ (¬ K z y → K 0 z) ∧
        K z (y+1) := by
  obtain ⟨vx,rest⟩ := plain h e
  cases rest with
  | fork vz tip u l tail => exact ⟨vx,vz,tip,u,l,link tail⟩

end Routing
end
end Bridge.Forward
