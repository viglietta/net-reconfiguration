import Bridge.PatchSector

namespace Bridge.Forward.Fan
open ConvexUnfolding MaskAdapter SectionI.Strong PairClasses
open ColumnFaces ColumnStars
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 650000

variable {D : BinaryTarget.Data} {M : Mesh} {mask fs : List Bool}
    {x y : Column.Triangle} {a b c t : Nat} {up : Bool}

def s1 (up : Bool) (a b t : Nat) : Column.Triangle :=
  if up then (b,a,t) else (a,b,t)
def s2 (up : Bool) (a b : Nat) : Column.Triangle :=
  if up then (1,a,b) else (1,b,a)
def t1 (up : Bool) (a c : Nat) : Column.Triangle :=
  if up then (1,c,a) else (1,a,c)
def t2 (up : Bool) (a c : Nat) : Column.Triangle :=
  if up then (c,0,a) else (a,0,c)
def t3 (up : Bool) (a t : Nat) : Column.Triangle :=
  if up then (a,0,t) else (0,a,t)

def Group (up : Bool) (a b c t : Nat) := [s1 up a b t,s2 up a b,t1 up a c,t2 up a c,t3 up a t]
def Tip (up : Bool) (a b t : Nat) := [s1 up a b t,t3 up a t,t3 (!up) b t]

structure Opening (K : Nat → Nat → Prop) (fs : List Bool) (up : Bool) (a b c t : Nat) : Prop where
  star : Star fs a (Group up a b c t)
  tip : Star fs t (Tip up a b t)
  ord : 1 < a ∧ a ≠ b ∧ a ≠ c ∧ a < t ∧ 1 < b ∧ b < t
  left : K 0 a
  partner : K a b
  spine : K a c
  brace : K 0 t
  opposite : K b t
  slit : ¬ K a t
  outer : ¬ K 1 a

def Cross (up : Bool) (a b c t : Nat) (x y : Column.Triangle) :=
  (x = s1 up a b t ∨ x = s2 up a b) ∧
  (y = t1 up a c ∨ y = t2 up a c ∨ y = t3 up a t) ∧
  ¬ (x = s1 up a b t ∧ y = t3 up a t)

def Opposed (up : Bool) (a b c t : Nat) (x y : Column.Triangle) :=
  Cross up a b c t x y ∨ Cross up a b c t y x

variable (reg : RegisteredPatch.Body D M fs id)

private theorem s_edge (st : Star fs a (Group up a b c t))
    (ne : a ≠ b) (live : reg.full.kept mask a b) :
    Same D M mask a (s1 up a b t) (s2 up a b) :=
  across reg st (by simp [Group]) (by simp [Group]) ne (.inl live)
    (by cases up <;> simp [s1,Column.corner]) (by cases up <;> simp [s2,Column.corner])

private theorem t_edge (st : Star fs a (Group up a b c t))
    (ne : a ≠ c) (live : reg.full.kept mask a c) :
    Same D M mask a (t1 up a c) (t2 up a c) :=
  across reg st (by simp [Group]) (by simp [Group]) ne (.inl live)
    (by cases up <;> simp [t1,Column.corner]) (by cases up <;> simp [t2,Column.corner])

private theorem left_edge (st : Star fs a (Group up a b c t))
    (lo : 1 < a) (live : reg.full.kept mask 0 a) :
    Same D M mask a (t2 up a c) (t3 up a t) :=
  across reg st (by simp [Group]) (by simp [Group]) (a:=0) (by omega) (.inr live)
    (by cases up <;> simp [t2,Column.corner]) (by cases up <;> simp [t3,Column.corner])

theorem opening (st : Star fs a (Group up a b c t)) (ty : Star fs t (Tip up a b t))
    (ord : 1 < a ∧ a ≠ b ∧ a ≠ c ∧ a < t ∧ 1 < b ∧ b < t)
    (via : Routing.Via (reg.full.kept mask 0 a) (reg.full.kept mask 1 a)
      (reg.full.kept mask a b))
    (spine : reg.full.kept mask a c)
    (tip : Routing.Via (reg.full.kept mask a t) (reg.full.kept mask b t)
      (reg.full.kept mask 0 t))
    (cond : ¬ reg.full.kept mask a t → reg.full.kept mask 0 a)
    (hx : x ∈ faces fs) (cx : Column.corner x a)
    (hy : y ∈ faces fs) (cy : Column.corner y a)
    (apart : Unglued M mask (index D x) (index D y)) :
    Opening (reg.full.kept mask) fs up a b c t ∧ Opposed up a b c t x y := by
  have s := s_edge reg st ord.2.1 via.2
  have r := t_edge reg st ord.2.2.1 spine
  have bad : ¬ Same D M mask a x y := fun eq => eq.impossible reg hx hy apart
  have mx := (st _).mp ⟨hx,cx⟩
  have my := (st _).mp ⟨hy,cy⟩
  simp only [Group,List.mem_cons,List.not_mem_nil,or_false] at mx my
  have slit : ¬ reg.full.kept mask a t := by
    intro live
    have g : Same D M mask a (s1 up a b t) (t3 up a t) :=
      across reg st (by simp [Group]) (by simp [Group]) (a:=t) (by omega) (.inl live)
        (by cases up <;> simp [s1,Column.corner]) (by cases up <;> simp [t3,Column.corner])
    have link : Same D M mask a (s1 up a b t) (t1 up a c) := by
      rcases via.1 with ⟨l,_⟩|⟨rr,_⟩
      · exact g.trans ((left_edge reg st ord.1 l).symm.trans r.symm)
      · exact s.trans (across reg st (by simp [Group]) (by simp [Group]) (a:=1)
          (by omega) (.inr rr) (by cases up <;> simp [s2,Column.corner])
          (by cases up <;> simp [t1,Column.corner]))
    have all (f : Column.Triangle)
        (mf : f = s1 up a b t ∨ f = s2 up a b ∨ f = t1 up a c ∨ f = t2 up a c ∨ f = t3 up a t) :
        Same D M mask a (s1 up a b t) f := by
      rcases mf with rfl|rfl|rfl|rfl|rfl
      · exact .refl _
      · exact s
      · exact link
      · exact link.trans r
      · exact g
    exact bad ((all _ mx).symm.trans (all _ my))
  have left := cond slit
  have l := left_edge reg st ord.1 left
  have outer : ¬reg.full.kept mask 1 a := by have := via.1; grind only
  have partner : reg.full.kept mask b t := by have := tip.1; grind only
  refine ⟨⟨st,ty,ord,left,via.2,spine,tip.2,partner,slit,outer⟩,?_⟩
  have gluedTip : Same D M mask t (s1 up a b t) (t3 up a t) := by
    have one : Same D M mask t (s1 up a b t) (t3 (!up) b t) :=
      across reg ty (by simp [Tip]) (by simp [Tip]) (a:=b) (by omega) (.inr partner)
        (by cases up <;> simp [s1,Column.corner]) (by cases up <;> simp [t3,Column.corner])
    exact one.trans (across reg ty (by simp [Tip]) (by simp [Tip]) (a:=0) (by omega)
      (.inr tip.2) (by cases up <;> simp [t3,Column.corner]) (by cases up <;> simp [t3,Column.corner]))
  have noTip : ¬ Same D M mask t x y := fun eq => eq.impossible reg hx hy apart
  have side (f : Column.Triangle)
      (mf : f = s1 up a b t ∨ f = s2 up a b ∨ f = t1 up a c ∨ f = t2 up a c ∨ f = t3 up a t) :
      ((f = s1 up a b t ∨ f = s2 up a b) ∧ Same D M mask a (s1 up a b t) f) ∨
      ((f = t1 up a c ∨ f = t2 up a c ∨ f = t3 up a t) ∧ Same D M mask a (t2 up a c) f) := by
    rcases mf with rfl|rfl|rfl|rfl|rfl
    · exact .inl ⟨.inl rfl,.refl _⟩
    · exact .inl ⟨.inr rfl,s⟩
    · exact .inr ⟨.inl rfl,r.symm⟩
    · exact .inr ⟨.inr (.inl rfl),.refl _⟩
    · exact .inr ⟨.inr (.inr rfl),l⟩
  rcases side x mx with ⟨fx,px⟩|⟨fx,px⟩ <;> rcases side y my with ⟨fy,py⟩|⟨fy,py⟩
  · exact (bad (px.symm.trans py)).elim
  · exact .inl ⟨fx,fy,by rintro ⟨rfl,rfl⟩; exact noTip gluedTip⟩
  · exact .inr ⟨fy,fx,by rintro ⟨rfl,rfl⟩; exact noTip gluedTip.symm⟩
  · exact (bad (px.symm.trans py)).elim

theorem Opening.s (o : Opening (reg.full.kept mask) fs up a b c t) :
    Same D M mask a (s1 up a b t) (s2 up a b) := s_edge reg o.star o.ord.2.1 o.partner

theorem Opening.r (o : Opening (reg.full.kept mask) fs up a b c t) :
    Same D M mask a (t1 up a c) (t3 up a t) :=
  (t_edge reg o.star o.ord.2.2.1 o.spine).trans (left_edge reg o.star o.ord.1 o.left)

theorem Opening.l (o : Opening (reg.full.kept mask) fs up a b c t) :
    Same D M mask a (t2 up a c) (t3 up a t) := left_edge reg o.star o.ord.1 o.left

end
end Bridge.Forward.Fan
