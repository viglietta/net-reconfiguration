import Bridge.PatchGeometry

namespace Bridge.Forward.Fan
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity
open SectionI.Fib.Hol SingleCut Chain Chain.Cuts ColumnFaces ColumnStars
open Chain.Patch (dart mark schedule)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 600000

variable {ι : Type} {d : Problem ι} {p q L : Nat}
    {K : Nat → Nat → Prop} {fs mask : List Bool} {v w : Nat}
    {D : BinaryTarget.Data} {M : Mesh} {x y : Column.Triangle}

private theorem other {a b : Nat} (via : Routing.Via (K 0 v) (K 1 v) (K a b))
    (sym : ∀ i j, K i j → K j i) (hw : w < 2) (off : ¬ K v w) {z : Nat} (hz : z < 2)
    (ne : z ≠ w) : K v z := by
  have opt := via.1
  have za : K 0 v → K v 0 := sym _ _
  have zb : K 1 v → K v 1 := sym _ _
  have : z = 0 ∨ z = 1 := by omega
  have : w = 0 ∨ w = 1 := by omega
  grind only

private theorem ordinary_block (h : Routing.At K fs) (sym : ∀ i j, K i j → K j i)
    {pre tail : List Bool} (e : false::fs = pre ++ false::tail)
    (pl : tail = [] ∨ ∃ t, tail = false::t)
    (hw : w < 2) (off : ¬ K (next pre) w) :
    Boundary K fs [next pre] (next pre) w := by
  intro z hz f hf cf r cr ne out diff
  obtain rfl := List.mem_singleton.mp hz
  obtain ⟨via,left⟩ := Routing.plain h e
  have prev := sym _ _ via.2
  have base (r0 : r < 2) : K (next pre) r :=
    other via sym hw off r0 (by grind only)
  rcases pl with rfl|⟨t,rfl⟩
  · have m := (ColumnStars.terminal e (a:=prior pre) (z:=next pre) rfl rfl f).mp ⟨hf,cf⟩
    have : r < 2 ∨ r = prior pre := by
      simp only [Column.corner,List.mem_cons,List.not_mem_nil] at cr m
      grind only
    exact this.elim base (fun e => e.symm ▸ prev)
  · have m := (ColumnStars.plain e (a:=prior pre) (z:=next pre) (b:=next pre+1)
      rfl rfl rfl f).mp ⟨hf,cf⟩
    have : r < 2 ∨ r = prior pre ∨ r = next pre+1 := by
      simp only [Column.corner,List.mem_cons,List.not_mem_nil] at cr m
      grind only
    rcases this with h|rfl|rfl
    · exact base h
    · exact prev
    · exact Routing.link left

def BlockAt (d : Problem ι) (K : Nat → Nat → Prop) (v w : Nat) :=
  Boundary K (Sequence.flags d) [v] v w ∨
    ∃ t, Here d t ∧ v ≠ t ∧ Boundary K (Sequence.flags d) [v,t] v w

private theorem split_block {a b c t : Nat} {up : Bool} {l : ι × Bool}
    (m : Mark d l up a b c t)
    (st : Star (Sequence.flags d) a (Group up a b c t))
    (ty : Star (Sequence.flags d) t (Tip up a b t))
    (ord : 1 < a ∧ a ≠ b ∧ a ≠ c ∧ a < t ∧ 1 < b ∧ b < t)
    (via : Routing.Via (K 0 a) (K 1 a) (K a b))
    (spine : K a c)
    (tip : Routing.Via (K a t) (K b t) (K 0 t))
    (sym : ∀ i j, K i j → K j i) (hw : w < 2) (off : ¬ K a w) :
    BlockAt d K a w := by
  have boundary (S : List Nat) (ht : K a t ∨ t ∈ S) :
      ∀ f ∈ faces (Sequence.flags d), Column.corner f a → ∀ z, Column.corner f z →
        a ≠ z → z ∉ S → ¬ (a = a ∧ z = w) → K a z := by
    intro f hf cf z cz ne out diff
    have mem := (st f).mp ⟨hf,cf⟩
    have e : z < 2 ∨ z = b ∨ z = c ∨ z = t := by
      cases up <;> simp [Group,s1,s2,t1,t2,t3,Column.corner] at mem cz <;> grind only
    rcases e with small|rfl|rfl|rfl
    · exact other via sym hw off small (by grind only)
    · exact via.2
    · exact spine
    · exact ht.resolve_right out
  rcases tip.1 with ⟨yes,_⟩|⟨partner,_⟩
  · left
    intro z hz
    have e := List.mem_singleton.mp hz
    rw [e]
    exact boundary _ (.inl yes)
  · right
    refine ⟨t,m.live.2,by omega,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact boundary _ (.inr (by simp))
    · obtain rfl := List.mem_singleton.mp h
      intro f hf cf r cr ne out diff
      have mem := (ty _).mp ⟨hf,cf⟩
      have e : r = b ∨ r = 0 := by
        cases up <;> simp [Tip,s1,t3,Column.corner] at mem cr out <;> grind only
      rcases e with rfl|rfl
      · exact sym _ _ partner
      · exact sym _ _ tip.2

private theorem named (h : Routing.At K (Sequence.flags d)) (sym : ∀ i j, K i j → K j i)
    (fine : Precision d p q L) (hw : w < 2) (hx : x ∈ faces (Sequence.flags d))
    (l : ι × Bool) (u : Padded.Point d) (eq : u = .P l ∨ u = .Q l ∨ u = .Y l)
    (off : ¬ K (Sequence.num d u) w) (e : dart x (Sequence.num d u) w) :
    u ∈ column d ∧ BlockAt d K (Sequence.num d u) w := by
  obtain ⟨pre,post,es,m,n⟩ := addresses d fine l
  obtain ⟨_,_,col⟩ := pair_in_column d l
  let P := prior pre
  let X := next pre
  let Z := X+1
  let T := Z+1
  let B := T+1
  have ord : 1 < P ∧ P < X := bounds pre
  have es' : false::Sequence.flags d = (pre++[false]) ++ true::false::post := by simpa using es
  have first : prior (pre++[false]) = X := prior_append pre false
  have second : next (pre++[false]) = Z := by rw [Patch.next_step]; rfl
  have tip := ColumnStars.extra es' (y:=T) first second rfl
  obtain ⟨left,right,brace,_,_,side⟩ := Routing.split h es
  have changeOrder {v : Nat} {ts us : List Column.Triangle} (st : Star (Sequence.flags d) v ts)
      (eq : ∀ f, f ∈ ts ↔ f ∈ us) : Star (Sequence.flags d) v us :=
    fun f => (st f).trans (eq f)
  rcases eq with rfl|rfl|rfl
  · have nm : Sequence.num d (.P l) = X := m.anchor
    rw [nm] at off ⊢
    refine ⟨by rw [col]; simp,split_block m ?_ ?_ (by omega) ⟨left.1,right.2⟩
      (sym _ _ left.2) brace sym hw off⟩
    · apply changeOrder (ColumnStars.upper es (a:=P) (x:=X) (z:=Z) (y:=T) rfl rfl rfl rfl)
      intro f; simp [Group,s1,s2,t1,t2,t3]; grind only
    · apply changeOrder tip
      intro f; simp [Tip,s1,t3]; grind only
  · have nm : Sequence.num d (.Q l) = Z := n.anchor
    rw [nm] at off ⊢
    refine ⟨by rw [col]; simp,split_block n ?_ ?_ (by omega) ⟨right.1,sym _ _ right.2⟩
      side ⟨Or.symm brace.1,brace.2⟩ sym hw off⟩
    · apply changeOrder (ColumnStars.lower es' (y:=T) (b:=B) first second rfl rfl)
      intro f; simp [Group,s1,s2,t1,t2,t3]; grind only
    · apply changeOrder tip
      intro f; simp [Tip,s1,t3]; grind only
  · have nm : Sequence.num d (.Y l) = T := m.leaf
    rw [nm] at off e
    obtain ⟨cx,cw⟩ := endpoints e
    have mem := (tip _).mp ⟨hx,cx⟩
    have zero : w = 0 := by simp [Column.corner] at mem cw; grind only
    rw [zero] at off
    exact (off (sym _ _ brace.2)).elim

theorem radial_block (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (h : Routing.At (reg.full.kept mask) (Sequence.flags d)) (fine : Precision d p q L)
    (hv : Here d v) (hw : w < 2) (off : ¬reg.full.kept mask v w)
    (hx : x ∈ faces (Sequence.flags d)) (e : dart x v w) :
    ∃ u ∈ column d, Sequence.num d u = v ∧ BlockAt d (reg.full.kept mask) v w := by
  obtain ⟨u,mem,rfl⟩ := hv
  refine ⟨u,?_⟩
  have regCase {r : Padded.Point d} (on : r ∈ Sequence.order d) (keep : onColumn d r = true)
      (no : ∀ l, r ≠ .P l) (plain : mark d r = false)
      (cut : ¬reg.full.kept mask (Sequence.num d r) w) :
      r ∈ column d ∧ Sequence.num d r = Sequence.num d r ∧
      BlockAt d (reg.full.kept mask) (Sequence.num d r) w := by
    have present : r ∈ column d := List.mem_filter.mpr ⟨on,keep⟩
    refine ⟨present,rfl,.inl ?_⟩
    obtain ⟨pre,post,eq⟩ := List.append_of_mem present
    rw [Patch.number d _ _ _ eq] at cut ⊢
    have es := (schedule d).1.symm
    rw [eq,List.map_append,List.map_cons,plain] at es
    refine ordinary_block h (reg.full.sym _) es ?_ hw cut
    cases post with
    | nil => exact .inl rfl
    | cons b post =>
      rw [List.map_cons,next_plain d pre post r b eq no]
      exact .inr ⟨_,rfl⟩
  cases u with
  | P l =>
    obtain ⟨m,z⟩ := named h (reg.full.sym _) fine hw hx l _ (.inl rfl) off e
    exact ⟨m,rfl,z⟩
  | Q l =>
    obtain ⟨m,z⟩ := named h (reg.full.sym _) fine hw hx l _ (.inr (.inl rfl)) off e
    exact ⟨m,rfl,z⟩
  | Y l =>
    obtain ⟨m,z⟩ := named h (reg.full.sym _) fine hw hx l _ (.inr (.inr rfl)) off e
    exact ⟨m,rfl,z⟩
  | _ => exact regCase mem rfl (by simp) rfl off

theorem radial_shift {n : Nat} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {H C A k f : Nat} (s : Scene I reg p q H C A k f mask)
    (h : Routing.At (reg.full.kept mask) (Sequence.flags I.problem))
    (fine : Precision I.problem p q L)
    (hv : Here I.problem v) (hw : w < 2) (off : ¬reg.full.kept mask v w)
    (hx : x ∈ faces (Sequence.flags I.problem)) (e : dart x v w)
    (hy : y ∈ faces (Sequence.flags I.problem)) (g : dart y w v) (E : Point Rat)
    (nonneg : ∀ z, Here I.problem z →
      0 ≤ dot E (sub (position I.problem p q w) (position I.problem p q z))) :
    charge I.problem p q v * dot E (sub (position I.problem p q w) (position I.problem p q v)) ≤
      det E (sub (velocity s x w) (velocity s y w)) := by
  obtain ⟨_,_,_,one|⟨z,hz,ne,two⟩⟩ := radial_block reg h fine hv hw off hx e
  · have lim := (here_iff.mp hv).1
    rw [jump s fine [v] (by simp) (by simpa using hv) List.mem_cons_self
      (by simp; omega) one hx e hy g,lsum,lsum,Rat.add_zero]
    exact Rat.le_refl
  · have high := (here_iff.mp hz).1
    have lim := (here_iff.mp hv).1
    rw [jump s fine [v,z] (by simp [ne]) (by simp [hv,hz]) List.mem_cons_self
      (by simp; omega) two hx e hy g,lsum,lsum,lsum,Rat.add_zero]
    have pos := charge_min fine hz
    have unitpos := unit_pos I.problem
    have := Rat.mul_nonneg (by grind : 0 ≤ charge I.problem p q z) (nonneg z hz)
    grind only

end
end Bridge.Forward.Fan
