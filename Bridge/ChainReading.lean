import Bridge.ChainDarts
import Bridge.ChainTransfer

namespace Bridge.Chain.Patch
open ConvexUnfolding TriangleSemantics PlaneRigidity
open ConvexUnfolding.SectionI.Fib.Hol
open ConvexUnfolding.RationalArea (Q3)
open ColumnFaces Holonomy

def ids (t : Column.Triangle) (k : Fin 3) : Nat :=
  if k = 0 then t.1 else if k = 1 then t.2.1 else t.2.2

noncomputable def corners (flags : List Bool) (number : Column.Triangle → Nat)
    (other : Nat → Fin 3 → Nat) (i : Nat) := by
  classical
  exact if h : ∃ f ∈ faces flags, number f = i then ids h.choose else other i

def Distinct (flags : List Bool) (number : Column.Triangle → Nat) :=
  ∀ t ∈ faces flags, ∀ u ∈ faces flags, number t = number u → t = u

variable {flags : List Bool} {number : Column.Triangle → Nat}
    (other : Nat → Fin 3 → Nat) (fallback : Nat → Nat → Nat)

theorem corners_face (inj : Distinct flags number) (f : Column.Triangle) (hf : f ∈ faces flags) :
    corners flags number other (number f) = ids f := by
  classical
  have h : ∃ t ∈ faces flags, number t = number f := ⟨f,hf,rfl⟩
  rw [corners,dite_eq_left h,inj _ h.choose_spec.1 _ hf h.choose_spec.2]

private theorem edge (f : Column.Triangle) (v w : Nat) (h : dart f v w) :
    ∃ k l, k ≠ l ∧ ids f k = v ∧ ids f l = w := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨0,1,by decide,rfl,rfl⟩
  · exact ⟨1,2,by decide,rfl,rfl⟩
  · exact ⟨2,0,by decide,rfl,rfl⟩

private theorem facing {f : Column.Triangle} {v w r : Nat} (s : sector v w r f) :
    dart f v w ∧ dart f r v := by
  rcases s with rfl|rfl|rfl <;> simp [dart]

theorem sweep (inj : Distinct flags number)
    (v : Nat) (ts : List Column.Triangle) (ns rs : List Nat)
    (inside : ∀ t ∈ ts, t ∈ faces flags) (fan : Fan v ts ns rs) :
    let lf := lookup flags number fallback
    let id := corners flags number other
    (∀ q ∈ ns.zip rs, lf q.2 v = lf v q.1) ∧
    ns.map (lf v) = ts.map number ∧
    (∀ w ∈ ns, adjacent id v w (lf v w)) ∧ (∀ w ∈ rs, adjacent id v w (lf w v)) := by
  intro lf id
  induction fan with
  | nil => simp
  | @cons w r f ts ns rs s fan ih =>
    have hf := inside f List.mem_cons_self
    obtain ⟨cc,eq,fw,bw⟩ := ih (fun t ht => inside t (List.mem_cons_of_mem _ ht))
    obtain ⟨u,t⟩ := facing s
    have a : lf v w = number f := lookup_face _ _ _ _ hf _ _ u
    have b : lf r v = number f := lookup_face _ _ _ _ hf _ _ t
    have c : id (number f) = ids f := corners_face other inj f hf
    refine ⟨?_,by rw [List.map_cons,List.map_cons,a,eq],?_,?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|h
      · exact b.trans a.symm
      · exact cc _ h
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|h
      · rw [a,adjacent,c]; exact edge _ _ _ u
      · exact fw _ h
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|h
      · rw [b,adjacent,c]
        obtain ⟨k,l,ne,hk,hl⟩ := edge _ _ _ t
        exact ⟨l,k,Ne.symm ne,hl,hk⟩
      · exact bw _ h

noncomputable section
variable {ι : Type} (d : SingleCut.Problem ι) {p q L : Nat} (outside : Nat → Q3)

def positions (p q : Nat) (i : Nat) : Q3 :=
  if i < 3+Padded.count d then vertex d p q i else outside i

theorem physical (v : Padded.Point d) :
    positions d outside p q (Sequence.num d v) = point d p q v := by
  rw [positions,ite_eq_left (Sequence.bound d v),decode]

theorem triangle_read (inj : Distinct (Sequence.flags d) number)
    (f : Column.Triangle) (hf : f ∈ faces (Sequence.flags d)) :
    face (positions d outside p q) (corners (Sequence.flags d) number other) (number f) =
      triangle (vertex d p q) f := by
  have bound (a : Nat) (h : Column.corner f a) : a < 3+Padded.count d := by
    have hi := (coherent _).below f ((face_iff _ _).mp hf) a h
    rw [Column.size] at hi
    have := Sequence.flags_count d
    omega
  have a := bound f.1 (.inl rfl)
  have b := bound f.2.1 (.inr (.inl rfl))
  have c := bound f.2.2 (.inr (.inr rfl))
  rw [face,corners_face other inj f hf]
  change (positions d outside p q f.1,positions d outside p q f.2.1,
    positions d outside p q f.2.2) = _
  simp [positions,triangle,a,b,c]

def neighbors (p q : Nat) (external : Nat → List Nat) (i : Nat) : List Nat := by
  classical
  exact if h : ∃ v, Sequence.num d v = i ∧ Indexed d p q v
    then h.choose_spec.2.choose_spec.choose else external i

theorem neighbors_spec (fine : Precision d p q L) (external : Nat → List Nat)
    (v : Padded.Point d) (mem : v ∈ Sequence.order d) :
    let ns := neighbors d p q external (Sequence.num d v)
    ∃ ts, ColumnStars.Star (Sequence.flags d) (Sequence.num d v) ts ∧
      ns.Nodup ∧ Fan (Sequence.num d v) ts ns (Stars.rotate ns) ∧
      ts.map (triangle (vertex d p q)) = star d p q v := by
  classical
  intro ns
  have h : ∃ x, Sequence.num d x = Sequence.num d v ∧ Indexed d p q x :=
    ⟨v,rfl,indexed d fine v mem⟩
  have eq := Sequence.inject d h.choose_spec.1
  have result := h.choose_spec.2.choose_spec.choose_spec
  unfold ns neighbors
  rw [dite_eq_left h]
  have transfer (x : Padded.Point d) (ts : List Column.Triangle) (rs : List Nat) (a : x = v)
      (ok : ColumnStars.Star (Sequence.flags d) (Sequence.num d x) ts ∧ rs.Nodup ∧
        Fan (Sequence.num d x) ts rs (Stars.rotate rs) ∧
        ts.map (triangle (vertex d p q)) = star d p q x) :
      ColumnStars.Star (Sequence.flags d) (Sequence.num d v) ts ∧ rs.Nodup ∧
        Fan (Sequence.num d v) ts rs (Stars.rotate rs) ∧
        ts.map (triangle (vertex d p q)) = star d p q v := by subst x; exact ok
  exact ⟨_,transfer _ _ _ eq result⟩

def Field (flags : List Bool) (number : Column.Triangle → Nat)
    (pt : Nat → Q3) (u : Nat → Nat → Point Rat) :=
  ∀ f ∈ faces flags, strain pt (corners flags number other) u (number f)

theorem read_all (inj : Distinct (Sequence.flags d) number)
    (fine : Precision d p q L) (external : Nat → List Nat)
    (u : Nat → Nat → Point Rat)
    (field : Field other (Sequence.flags d) number (positions d outside p q) u)
    (s : Padded.Point d) (mem : s ∈ Sequence.order d) :
    let v := Sequence.num d s
    let ns := neighbors d p q external v
    let lf := lookup (Sequence.flags d) number fallback
    let pt := positions d outside p q
    ns.Nodup ∧ Cyclic lf v ns ∧
      kap (Holonomy.pos pt) u lf v ns = κ d p q s ∧ Holonomy.pos pt v = Chain.pos d p s := by
  intro v ns lf pt
  let id := corners (Sequence.flags d) number other
  obtain ⟨ts,stars,nd,fan,images⟩ := neighbors_spec d fine external s mem
  have inside (t : Column.Triangle) (ht : t ∈ ts) : t ∈ faces (Sequence.flags d) :=
    ((stars _).mpr ht).1
  obtain ⟨cyc,map,fw,bw⟩ := sweep other fallback inj v ts ns _ inside fan
  have rot : Stars.rotate ns = rot1 ns := by cases ns <;> rfl
  rw [rot] at cyc bw
  refine ⟨nd,cyc,at_source pt id u lf d fine s mem v ns cyc (physical d outside s) ?_ ?_ ?_⟩
  · change ns.map ((face pt id) ∘ (lf v)) = _
    rw [← List.map_map,show ns.map (lf v) = ts.map number from map,List.map_map,← images]
    exact List.map_congr_left (fun t ht => triangle_read other d outside inj t (inside _ ht))
  · intro w hw
    have b (xs : List Nat) (a : w ∈ xs) : w ∈ rot1 xs := by
      cases xs <;> simp [rot1] at a ⊢ <;> grind only
    exact ⟨fw w hw,bw w (b ns hw)⟩
  · intro w hw
    have mapped : lf v w ∈ ts.map number := by
      rw [← map]; exact List.mem_map_of_mem hw
    obtain ⟨f,hf,e⟩ := List.mem_map.mp mapped
    rw [← e]
    exact field f (inside _ hf)

end
end Bridge.Chain.Patch
