import Bridge.ChainCuts

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity
open ConvexUnfolding.SectionI TheoremT Fib.CT Fib.Hol
open ColumnFaces Registered Patch Holonomy
open SingleCut

private theorem fan_sides {v : Nat} {ts : List Column.Triangle} {xs ys : List Nat}
    (fan : Fan v ts xs ys) (w : Nat) :
    (w ∈ xs → ∃ t ∈ ts, dart t v w) ∧ (w ∈ ys → ∃ t ∈ ts, dart t w v) := by
  induction fan with
  | nil => simp
  | @cons x y f ts xs ys s fan ih =>
    have h : dart f v x ∧ dart f y v := by rcases s with rfl|rfl|rfl <;> simp [dart]
    constructor
    · intro hw
      rcases List.mem_cons.mp hw with rfl|rest
      · exact ⟨_,List.mem_cons_self,h.1⟩
      · obtain ⟨t,ht,e⟩ := ih.1 rest
        exact ⟨_,List.mem_cons_of_mem _ ht,e⟩
    · intro hw
      rcases List.mem_cons.mp hw with rfl|rest
      · exact ⟨_,List.mem_cons_self,h.2⟩
      · obtain ⟨t,ht,e⟩ := ih.2 rest
        exact ⟨_,List.mem_cons_of_mem _ ht,e⟩

private theorem incident {v : Nat} {ts : List Column.Triangle} {xs ys : List Nat}
    (fan : Fan v ts xs ys) (w : Nat) (ne : w ≠ v) (t : Column.Triangle)
    (ht : t ∈ ts) (hw : Column.corner t w) : w ∈ xs ∨ w ∈ ys := by
  induction fan with
  | nil => contradiction
  | @cons x y f ts xs ys s fan ih =>
    rcases List.mem_cons.mp ht with rfl|rest
    · rcases s with rfl|rfl|rfl <;> simp only [Column.corner,List.mem_cons] at hw ⊢ <;> grind only
    · exact (ih rest).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

private theorem rot_mem (xs : List Nat) (w : Nat) : w ∈ Stars.rotate xs ↔ w ∈ xs := by
  cases xs <;> simp [Stars.rotate] <;> grind only

theorem endpoints {f : Column.Triangle} {v w : Nat} (h : dart f v w) :
    Column.corner f v ∧ Column.corner f w := by
  unfold Column.corner
  unfold dart at h
  grind only

private theorem unequal {ι : Type} {d : Problem ι} {p q : Nat}
    {f : Column.Triangle} (h : ccw (triangle (vertex d p q) f)) :
    f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1 := by
  simp only [ccw,triangle,Faces.orient,ExtraAngle.det,ExtraAngle.sub] at h
  refine ⟨?_,?_,?_⟩ <;> intro eq <;> rw [eq] at h <;> grind only

noncomputable section
variable {ι : Type} {d : Problem ι} {D : BinaryTarget.Data} {M : Mesh}
  {mask : List Bool} {p q L : Nat} {t : Table}
  (fine : Precision d p q L)

def Here (d : Problem ι) (z : Nat) := ∃ v ∈ Sequence.order d, Sequence.num d v = z

theorem link (fine : Precision d p q L) {v w : Nat} (hv : Here d v) (hw : w ∈ ns d p q t v) :
    v ≠ w ∧ ∃ f ∈ faces (Sequence.flags d), ∃ g ∈ faces (Sequence.flags d),
      f ≠ g ∧ dart f v w ∧ dart g w v ∧
      ccw (triangle (vertex d p q) f) ∧ ccw (triangle (vertex d p q) g) := by
  obtain ⟨s,mem,rfl⟩ := hv
  obtain ⟨ts,stars,_,fan,images⟩ := neighbors_spec d fine t.external s mem
  obtain ⟨u,k⟩ := fan_sides fan w
  obtain ⟨f,hf,a⟩ := u hw
  obtain ⟨g,hg,b⟩ := k ((rot_mem _ _).mpr hw)
  have pos (t : Column.Triangle) (ht : t ∈ ts) : ccw (triangle (vertex d p q) t) := by
    apply positive_star d fine s mem
    rw [← images]
    exact List.mem_map_of_mem ht
  have clean := unequal (pos f hf)
  have ne : Sequence.num d s ≠ w := by unfold dart at a; grind only
  refine ⟨ne,f,((stars _).mpr hf).1,g,((stars _).mpr hg).1,?_,a,b,pos _ hf,pos _ hg⟩
  rintro rfl
  unfold dart at a b
  grind only

theorem reciprocal (fine : Precision d p q L) {v w : Nat} (hv : Here d v) (hw : Here d w)
    (h : w ∈ ns d p q t v) : v ∈ ns d p q t w := by
  obtain ⟨ne,f,hf,_,_,_,side,_⟩ := link fine hv h
  obtain ⟨s,mem,rfl⟩ := hw
  obtain ⟨ts,stars,_,fan,_⟩ := neighbors_spec d fine t.external s mem
  have both := endpoints side
  have t := incident fan v ne f ((stars _).mp ⟨hf,both.2⟩) both.1
  exact t.elim (fun h => h) ((rot_mem _ _).mp)

variable (registered : RegisteredPatch.Body D M (Sequence.flags d) id)
  (route : RouteValid M mask (traversal M mask))
include registered route

private theorem along (s : Local d D M mask p q t) (f : Column.Triangle)
    (hf : f ∈ faces (Sequence.flags d)) (pos : ccw (triangle (vertex d p q) f))
    (v w : Nat) (a : Column.corner f v) (b : Column.corner f w) (ne : v ≠ w) :
    let j := addr D M mask f
    let P := pt d p q t
    let e := sub (Holonomy.pos P w) (Holonomy.pos P v)
    sq e ≠ 0 ∧ 2*dot e (sub (vel D M mask t j w) (vel D M mask t j v)) =
      ((P w).z-(P v).z)*((P w).z-(P v).z) := by
  intro j P e
  let k := corners (Sequence.flags d) (addr D M mask) (labs D M mask)
  have names : k j = ids f := corners_face _ (Registered.distinct registered route) f hf
  have at_id (u : Nat) (inside : Column.corner f u) : ∃ l, k j l = u := by
    rw [names]
    rcases inside with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨l,hl⟩ := at_id v a
  obtain ⟨r,hr⟩ := at_id w b
  have valid : ccw (face P k j) := by
    rw [show face P k j = _ from triangle_read (p:=p) (q:=q) (labs D M mask) d t.outside
      (Registered.distinct registered route) f hf]
    exact pos
  have nonzero := corner_length P k j (Rat.ne_of_gt valid) l r (by intro h; subst l; grind only)
  have hit : strain P k (vel D M mask t) j := from_tree registered route s f hf
  have eq := hit l r
  rw [height,height,hl,hr] at eq
  rw [hl,hr] at nonzero
  exact ⟨nonzero,eq⟩

theorem compatible (fine : Precision d p q L) (s : Local d D M mask p q t)
    {v w : Nat} (hv : Here d v) (hw : w ∈ ns d p q t v) :
    EdgeCompat (Holonomy.pos (pt d p q t)) (vel D M mask t) (lf d D M mask t) v w := by
  obtain ⟨ne,f,hf,g,hg,_,a,b,u,r⟩ := link fine hv hw
  obtain ⟨x,y⟩ := endpoints a
  obtain ⟨y',x'⟩ := endpoints b
  obtain ⟨len,ea⟩ := along registered route s f hf u v w x y ne
  have eb := (along registered route s g hg r v w x' y' ne).2
  refine ⟨len,?_⟩
  rw [lf,lookup_face _ _ _ _ hf _ _ a,lookup_face _ _ _ _ hg _ _ b]
  grind only

end
end Bridge.Chain.Cuts
