import Bridge.MetricCharge

namespace Bridge.Metric
open SingleCut Leaf

variable {ι V : Type} {d : Problem ι} {m n k : Nat}
    {b : Body d V m} {x y : ι → Bool}

theorem validPath {a c : Masks.Mask m} (ha : b.valid a = true) (hc : b.valid c = true)
    (p : Path (Masks.Step b.valid) a c n) : Path b.move ⟨a,ha⟩ ⟨c,hc⟩ n := by
  induction p with
  | refl => exact .refl _
  | @step i j _ _ e _ ih =>
    have edge : b.move ⟨i,ha⟩ ⟨j,e.2.1⟩ := e
    exact .step edge (ih e.2.1 hc)

open Padded
variable {t : Labels d m} {test : Masks.Mask m → Bool}
    {s c z : (body d t test).Valid}

theorem segment (rows : ∀ e, (t.row e).inside → t.row e ∈ RowSchedule.rows d)
    (g : (body d t test).G1)
    (a : Reading (body d t test) s x) (b' : Reading (body d t test) c y)
    (p : Path (body d t test).move s c n)
    (held : (body d t test).patch.Retains c x) : ∃ j, Flips d x y j ∧ j ≤ n := by
  by_cases diff : ∃ i, x i ≠ y i
  · obtain ⟨i,hi⟩ := diff
    refine ⟨_,Walk.single ⟨a.legal,b'.legal,i,hi,?_⟩,price rows g a b' p i hi⟩
    intro j hj
    rcases held i j (Ne.symm hj) with u | u
    · exact (hi ((b'.code i _).mp u).symm).elim
    · exact ((b'.code j _).mp u).symm
  · have same : x = y := funext fun i => Classical.byContradiction fun h => diff ⟨i,h⟩
    subst y
    exact ⟨0,.refl _,Nat.zero_le _⟩

theorem project (rows : ∀ e, (t.row e).inside → t.row e ∈ RowSchedule.rows d)
    (g : (body d t test).G1)
    (origin : Reading (body d t test) z x)
    (paid : Path (body d t test).move z s k)
    (held : (body d t test).patch.Retains s x)
    (offset : mass (fixed d) (w d) ((body d t test).side s.val) = first d)
    (finish : Reading (body d t test) c y)
    (path : Path (body d t test).move s c n) :
    ∃ j, Flips d x y j ∧ j ≤ k+n := by
  have des := design d t test
  have window := Body.window des g
  induction path generalizing z x k with
  | refl => exact segment rows g origin finish paid held
  | @step a b c n e _ ih =>
    have off : mass (fixed d) (w d) ((body d t test).side b.val) = first d :=
      (Body.fixed_mass des g (s := a) (t := b) (.single e)).symm.trans offset
    by_cases top : (body d t test).patch.load a = (body d t test).cap
    · obtain ⟨u,hu⟩ := ofCeiling des g offset top
      obtain ⟨j,pre,lim⟩ := segment rows g origin hu paid held
      have next : (body d t test).patch.Retains b u := by
        intro i l ne
        by_cases p : (body d t test).patch.picked b i (u i)
        · exact .inl p
        right
        apply Classical.byContradiction
        intro q
        have eq := (window.loss e ((hu.code i _).mpr rfl) p).2 l _ ((hu.code l _).mpr rfl) q
        exact ne (congrArg Prod.fst eq)
      obtain ⟨r,post,maxr⟩ := ih hu (Walk.single e) next off finish
      exact ⟨_,pre.trans post,by unfold unitCost at *; omega⟩
    · have keep : ∀ i, (body d t test).patch.picked a i (x i) →
          (body d t test).patch.picked b i (x i) :=
        fun i old => Classical.byContradiction fun gone => top (window.loss e old gone).1
      have next : (body d t test).patch.Retains b x :=
        fun i l ne => (held i l ne).imp (keep i) (keep l)
      obtain ⟨j,r,lim⟩ := ih origin (paid.trans (.single e)) next off finish
      exact ⟨j,r,by unfold unitCost at *; omega⟩

theorem lower (rows : ∀ e, (t.row e).inside → t.row e ∈ RowSchedule.rows d)
    (g : (body d t test).G1) (f : (body d t test).G2)
    (hx : Marked.models d.cnf x) (hy : Marked.models d.cnf y)
    (h : Path (Masks.Step test) ((body d t test).endpoint x) ((body d t test).endpoint y) n) :
    ∃ k, Flips d x y k ∧ k ≤ n := by
  have a := endpoint g hx (f.endpoint_valid hx)
  have b' := endpoint g hy (f.endpoint_valid hy)
  have p := validPath (b := body d t test) (f.endpoint_valid hx) (f.endpoint_valid hy) h
  simpa only [Nat.zero_add] using project rows g a (.refl _) a.code.retains
    (baseline d t test x) b' p

end Bridge.Metric
