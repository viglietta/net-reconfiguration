import Bridge.RowsFromFrame

namespace Bridge.RowOwnership
open SingleCut Spokes Plan Padded RowSchedule RowsFromFrame
open ConvexUnfolding.MaskAdapter (Mesh)
open ConvexUnfolding.SectionI.H1Cert
noncomputable section

variable {ι : Type} (d : Problem ι) {m : Nat}
    (t : Labels d m) (a : SingleCut.Column.Seats ι)
    (j : SingleCut.Column.Switches (Slots.Item d.cnf))

abbrev E := t.adj (place t.layout a j)

private theorem chosen {r : Entry d} (has : ∃ e, t.row e = r)
    (inside : r.inside) (on : r.selected a j = true) :
    E d t a j r.ends.1 r.ends.2 := by
  obtain ⟨e,he⟩ := has
  refine ⟨e,?_,?_,Or.inl ?_⟩
  · change (t.row e).inside
    rwa [he]
  · change (t.row e).selected a j = true
    rwa [he]
  · simp [he]

private theorem pick (z : Site ι (Slots.Item d.cnf)) :
    let r : Entry d := .pick z (bit a j z)
    E d t a j r.ends.1 r.ends.2 := by
  exact chosen d t a j ⟨_,(t.spec _ z _).mpr rfl⟩ trivial (by simp [Row.selected,Row.index])

def Assigned : Prop := ∀ r ∈ rows d, ∃ e, t.row e = r

theorem reaches (all : Assigned d t) (v : Point d) :
    Reach (E d t a j) v (root (owner a j v)) := by
  cases v with
  | left | right => exact .refl _
  | first => exact t.start_path a j
  | last => exact .single (chosen d t a j (all _ (finish d)) trivial rfl)
  | spacer i => exact .single (chosen d t a j (all _ (support d i)) trivial rfl)
  | P l => exact .single (pick d t a j (.pair l .P))
  | Q l => exact .single (pick d t a j (.pair l .Q))
  | ordinary i => exact .single (pick d t a j (.ordinary i))
  | Y l =>
    have y := pick d t a j (.pair l .Y)
    have p := pick d t a j (.pair l .P)
    have q := pick d t a j (.pair l .Q)
    cases eq : a l <;> simp only [bit,eq,setting,Row.ends,ite_true,Bool.false_eq_true,ite_false] at y p q
    all_goals first | exact .step y (.single p) | exact .step y (.single q)

theorem iff_root (all : Assigned d t) (v : Point d) (b : Bool) :
    Reach (E d t a j) v (root b) ↔ owner a j v = b := by
  constructor
  · intro p
    have eq := t.reached a j p
    cases b <;> exact eq
  · intro eq
    rw [← eq]
    exact reaches d t a j all v

theorem iff_connected (all : Assigned d t) (v w : Point d) :
    Reach (E d t a j) v w ↔ owner a j v = owner a j w := by
  refine ⟨t.reached a j, fun eq => ?_⟩
  have tail := (reaches d t a j all w).reverse SingleCut.Forest.cutAdj_symm
  rw [← eq] at tail
  exact (reaches d t a j all v).trans tail

private theorem pull {V : Type} {M : Mesh} {F : Frame M}
    {b : Body d V M.edges.length} (lab : Numbering b F) (mask : Masks.Mask M.edges.length)
    (top : F.index.kept (hinges mask) 2 3) (v w : V) :
    Reach (b.edges mask) v w ↔ Reach (ThirdRoot.graph F (hinges mask)) (lab.num v) (lab.num w) := by
  constructor
  · exact Reach.lift lab.num (fun e => .single ((lab.align rfl mask _ _).mp e))
  · suffices back : ∀ i k, Reach (ThirdRoot.graph F (hinges mask)) i k →
        ∀ x y, lab.num x = i → lab.num y = k → Reach (b.edges mask) x y from
      fun path => back _ _ path v w rfl rfl
    intro i k path
    induction path with
    | refl =>
      intro x y p q
      rw [lab.inject (p.trans q.symm)]
      exact .refl _
    | @step i t k edge _ ih =>
      intro x y p q
      have ht := (Dual.ie_lt (Bridge.Column.built F.flags).1.invariant.1 edge.1).2
      have notC : t ≠ 2 := by
        rintro rfl
        have three := Bridge.Column.third_only F.flags (Dual.ie_symm edge.1)
        exact edge.2 (three.symm ▸ F.index.sym _ _ _ top)
      obtain ⟨u,eq⟩ := lab.cover t ht notC
      exact .step ((lab.align rfl mask x u).mpr (by rw [p,eq]; exact edge))
        (ih u y eq q)

variable {n : Nat} {M : Mesh} (F : Frame M) (outside : Fin M.edges.length → Bool)
    (I : Instance n) (shape : F.flags = Sequence.flags I.problem)

def table := Installed.table I (generate F outside I shape)

theorem assigned : Assigned I.problem (table F outside I shape) := by
  intro r hr
  obtain ⟨e,_,eq⟩ := placed I.problem F outside shape hr
  exact ⟨e,eq⟩

variable (seats : SingleCut.Column.Seats (Sum (Fin n) Bool))
    (switches : SingleCut.Column.Switches (Slots.Item I.problem.cnf))

abbrev mask := place (table F outside I shape).layout seats switches

theorem top : F.index.kept (hinges (mask F outside I shape seats switches)) 2 3 := by
  have h : Row.outside false ∈ rows I.problem := by simp [rows]
  obtain ⟨e,he,eq⟩ := placed I.problem F outside shape h
  have keyEq := (internal I.problem F outside shape he).2
  rw [eq] at keyEq
  refine ⟨e.val,he,?_,FlagEdges.pair_iff.mpr keyEq.symm⟩
  rw [List.getD_eq_getElem?_getD,hingeAt]
  change !((classify I.problem F outside e).selected seats switches) = true
  rw [eq]
  rfl

theorem physical (x y : Point I.problem) :
    Reach (ThirdRoot.graph F (hinges (mask F outside I shape seats switches)))
        (Sequence.num I.problem x) (Sequence.num I.problem y) ↔
      owner seats switches x = owner seats switches y := by
  let c := Installed.chart I [] (generate F outside I shape) F shape (atEdges F outside I shape)
  exact (pull I.problem c _ (top F outside I shape seats switches) x y).symm.trans
    (iff_connected I.problem _ seats switches (assigned F outside I shape) x y)

def weight (d : Problem ι) (a : SingleCut.Column.Seats ι)
    (j : SingleCut.Column.Switches (Slots.Item d.cnf)) :=
  mass (.first :: .last :: rest d) (w d) (fun v => owner a j v = true)

def unscaled (d : Problem ι) (a : SingleCut.Column.Seats ι)
    (j : SingleCut.Column.Switches (Slots.Item d.cnf)) :=
  SingleCut.Column.base d.hardware a + SingleCut.Column.extra d.hardware j

theorem load : weight d a j = first d + σ d * unscaled d a j := by
  let val (v : Point d) := if owner a j v then w d v else 0
  have pairSum (ls : List (ι × Bool)) :
      ((ls.map Vertex.P).map val).sum + ((ls.map Vertex.Q).map val).sum =
        σ d * (ls.map fun l => SingleCut.Column.cost d.B (d.weight l) (a l)).sum := by
    induction ls with
    | nil => simp
    | cons l ls ih =>
      rw [List.map_cons,List.map_cons,List.map_cons,List.map_cons,List.map_cons,
          List.sum_cons,List.sum_cons,List.sum_cons,Nat.mul_add]
      have localEq : val (.P l) + val (.Q l) =
          σ d * SingleCut.Column.cost d.B (d.weight l) (a l) := by
        cases e : a l <;> simp [val,owner,w,cost,B,setting,e,SingleCut.Column.cost]
      omega
  have itemSum (js : List (Slots.Item d.cnf)) :
      ((js.map Vertex.ordinary).map val).sum =
        σ d * (js.map fun i => if j i then Slots.weight i else 0).sum := by
    induction js with
    | nil => simp
    | cons i js ih =>
      rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add,ih]
      cases e : j i <;> simp [val,owner,e,w,cost]
  have zeros {X : Type} (f : X → Point d) (off : ∀ x, owner a j (f x) = false)
      (xs : List X) : ((xs.map f).map val).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,ih]
      simp [val,off]
  have eq : weight d a j = ((Vertex.first :: Vertex.last :: rest d).map val).sum := by
    unfold weight mass val
    congr 1
    apply List.map_congr_left
    intro x _
    split <;> simp_all only
  rw [eq,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,rest,Inventory.items,
    pads,List.map_append,List.map_append,List.map_append,List.map_append,
    List.sum_append,List.sum_append,List.sum_append,List.sum_append,
    zeros Vertex.spacer (fun _ => rfl),zeros Vertex.Y (fun _ => rfl),pairSum,itemSum]
  change first d + (0 + (0 + (σ d * SingleCut.Column.base d.hardware a +
    σ d * SingleCut.Column.extra d.hardware j) + 0)) = _
  rw [unscaled,Nat.mul_add]
  omega

theorem load_iff (two : 2 ≤ d.labels.length) :
    (T d - h d ≤ weight d a j ∧ weight d a j ≤ T d + h d) ↔
      SingleCut.Column.Fits d.hardware a j := by
  have bound := LoadScale.window (M d) (h d) (σ d) d.B d.U
    (σ d * unscaled d a j) (Padded.width d).symm (LoadLimits.range d two).1
  rw [load]
  apply bound.trans
  change (σ d * (d.U-d.B) ≤ σ d * unscaled d a j ∧ σ d * unscaled d a j ≤ σ d*d.U) ↔
    unscaled d a j ≤ d.U ∧ d.U ≤ unscaled d a j + d.B
  rw [Nat.mul_le_mul_left_iff (scale_pos d),Nat.mul_le_mul_left_iff (scale_pos d)]
  omega

def physicalWeight :=
  mass (.first :: .last :: rest I.problem) (w I.problem) (fun x =>
    Reach (ThirdRoot.graph F (hinges (mask F outside I shape seats switches)))
      (Sequence.num I.problem x) 0)

theorem physical_load :
    physicalWeight F outside I shape seats switches = weight I.problem seats switches := by
  have eq (x : Point I.problem) := physical F outside I shape seats switches x .left
  simp only [Sequence.left,owner] at eq
  unfold physicalWeight weight
  rw [show (fun x => Reach (ThirdRoot.graph F (hinges (mask F outside I shape seats switches)))
      (Sequence.num I.problem x) 0) = (fun x => owner seats switches x = true) from
    funext (fun x => propext (eq x))]

theorem physical_load_iff :
    (T I.problem - h I.problem ≤ physicalWeight F outside I shape seats switches ∧
       physicalWeight F outside I shape seats switches ≤ T I.problem + h I.problem) ↔
      SingleCut.Column.Fits I.problem.hardware seats switches := by
  rw [physical_load]
  exact load_iff _ _ _ (Installed.two I)

end
end Bridge.RowOwnership
