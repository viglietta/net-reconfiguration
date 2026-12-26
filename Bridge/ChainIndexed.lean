import Bridge.ChainSchedule

namespace Bridge.Chain.Patch
open SingleCut Plan Padded ColumnStars
open ConvexUnfolding.SectionC SourceReferenceGradients
open ConvexUnfolding.RationalArea (Q3)

def sector (v w r : Nat) (f : Column.Triangle) :=
  f = (v,w,r) ∨ f = (w,r,v) ∨ f = (r,v,w)

inductive Fan (v : Nat) : List Column.Triangle → List Nat → List Nat → Prop
  | nil : Fan v [] [] []
  | cons {w r f ts ns rs} : sector v w r f → Fan v ts ns rs →
    Fan v (f::ts) (w::ns) (r::rs)

def triangle (pt : Nat → Q3) (t : Column.Triangle) := (pt t.1,pt t.2.1,pt t.2.2)

noncomputable section
variable {ι : Type} (d : Problem ι) {p q L : Nat}

def Indexed (p q : Nat) (v : Point d) :=
  ∃ ts ns, Star (Sequence.flags d) (Sequence.num d v) ts ∧
    ns.Nodup ∧
    Fan (Sequence.num d v) ts ns (Stars.rotate ns) ∧
    ts.map (triangle (vertex d p q)) = star d p q v

private theorem following_plain (pre post : List (Point d)) (v b : Point d)
    (e : column d = pre ++ v::b::post) (no : ∀ l, v ≠ .P l) : mark d b = false := by
  cases b with
  | Q l =>
    have ie := idx d pre _ v e
    have k := idx d (pre ++ [v]) post (.Q l) (by simpa using e)
    rw [consecutive,List.length_append,List.length_singleton] at k
    have hp : Vertex.P l ∈ column d := by
      obtain ⟨_,_,hp⟩ := pair_in_column d l
      rw [hp]; simp
    have hv : v ∈ column d := by rw [e]; simp
    classical
    apply False.elim
    apply no l
    have eq : (column d).idxOf v = (column d).idxOf (.P l) := by
      change index d v = index d (.P l)
      omega
    have a := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)
    have b := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hp)
    exact a.symm.trans ((by simp only [eq] : (column d)[(column d).idxOf v]'(List.idxOf_lt_length_iff.mpr hv) =
      (column d)[(column d).idxOf (.P l)]'(List.idxOf_lt_length_iff.mpr hp)).trans b)
  | _ => rfl

theorem next_step (vs : List Bool) (s : Bool) :
    next (vs ++ [s]) = (if s then (next vs)+2 else (next vs)+1) := by
  simp [next,advance,List.foldl_append]

theorem locate (fine : Precision d p q L) (pre post : List (Point d)) (v : Point d)
    (e : column d = pre ++ v::post) :
    ∃ a x cs, window d p q v = a::x::cs ∧ cs.length = post.length ∧
    vertex d p q (prior (pre.map (mark d))) = samplePoint a ∧
    vertex d p q (next (pre.map (mark d))) = samplePoint x := by
  obtain ⟨a,x,cs,w,_⟩ := read d fine v (by rw [e]; simp)
  have h := congrArg List.length w
  simp only [window,List.length_drop,line_length,idx d pre post v e,e,List.length_append,
    List.length_cons] at h
  refine ⟨a,x,cs,w,by omega,?_,?_⟩
  · rw [preceding d pre _ e,← idx d pre post v e]
    change samplePoint ((window d p q v).headD (0,0)) = _
    rw [w]; rfl
  · rw [following d pre post v e,← idx d pre post v e,← List.drop_drop]
    change samplePoint (((window d p q v).drop 1).headD (0,0)) = _
    rw [w]; rfl

theorem read_next (pre post : List (Point d)) (v b : Point d)
    (e : column d = pre ++ v::b::post) (a x y : Sample) (cs : List Sample)
    (w : window d p q v = a::x::y::cs) :
    vertex d p q (if mark d v then next (pre.map (mark d))+2 else next (pre.map (mark d))+1)
      = samplePoint y := by
  have r := following d (p:=p) (q:=q) (pre++[v]) post b (by simpa using e)
  rw [List.map_append,List.map_singleton,next_step,List.length_append,List.length_singleton] at r
  rw [r,← idx d pre _ v e, Nat.add_assoc,← List.drop_drop]
  change samplePoint (((window d p q v).drop 2).headD (0,0)) = _
  rw [w]; rfl

theorem ordinary_indexed (fine : Precision d p q L) (v : Point d)
    (mem : v ∈ column d) (plain : mark d v = false) (no : ∀ l, v ≠ .P l)
    (normal : star d p q v = regular (window d p q v)) :
    Indexed d p q v := by
  obtain ⟨pre,post,e⟩ := List.append_of_mem mem
  obtain ⟨a,x,cs,w,len,ha,hx⟩ := locate d fine pre post v e
  have flags := (schedule d).1.symm
  rw [e,List.map_append,List.map_cons,plain] at flags
  let t := pre.map (mark d)
  let A := prior t
  let X := next t
  have ord : 1 < A ∧ A < X := bounds t
  change vertex d p q A = _ at ha
  change vertex d p q X = _ at hx
  unfold Indexed
  rw [number d pre post v e,normal,w]
  cases post with
  | nil =>
    have : cs = [] := by simpa using len
    subst cs
    refine ⟨_,[A,0,1],ColumnStars.terminal flags (a:=A) rfl rfl,by simp; omega,?_,?_⟩
    · repeat' first | apply Fan.cons | exact Fan.nil | unfold sector; first | exact .inl rfl |
        exact .inr (.inl rfl) | exact .inr (.inr rfl)
    · change ([(A,0,X),(0,1,X),(1,A,X)].map (triangle (vertex d p q))) = _
      simp [triangle,left,right,ha,hx,regular,Stars.terminal]
  | cons b post =>
    cases cs with
    | nil => simp at len
    | cons y cs =>
      have hy := read_next d pre post v b e a x y cs w
      rw [plain] at hy
      change vertex d p q (X+1) = _ at hy
      rw [List.map_cons,following_plain d pre post v b e no] at flags
      refine ⟨_,[A,0,X+1,1],ColumnStars.plain flags (a:=A) (b:=X+1) rfl rfl rfl,by simp; omega,?_,?_⟩
      · repeat' first | apply Fan.cons | exact Fan.nil | unfold sector; first | exact .inl rfl |
          exact .inr (.inl rfl) | exact .inr (.inr rfl)
      · change ([(A,0,X),(X,0,X+1),(1,X,X+1),(1,A,X)].map (triangle (vertex d p q))) = _
        simp [triangle,left,right,ha,hx,hy,regular,Stars.plain]

private theorem follower (pre post : List (Point d)) (v b : Point d)
    (e : Sequence.order d = pre ++ v::b::post) :
    Sequence.num d b = Sequence.num d v + 1 := by
  let ms := Vertex.left :: Vertex.right :: pre
  have k : Sequence.names d = ms ++ v::b::post := by rw [Sequence.names,e]; rfl
  have hl : ms.length < (Sequence.names d).length := by simp [k]
  have hr : ms.length+1 < (Sequence.names d).length := by simp [k]
  have a := Sequence.onto d _ hl
  have c := Sequence.onto d _ hr
  rw [show (Sequence.names d)[ms.length] = v by simp [k]] at a
  rw [show (Sequence.names d)[ms.length+1] = b by simp [k]] at c
  simp [Sequence.num,a,c,ms]
  split <;> split <;> omega

theorem split_indexed (fine : Precision d p q L) (l : ι × Bool) :
    Indexed d p q (.P l) ∧ Indexed d p q (.Q l) ∧ Indexed d p q (.Y l) := by
  obtain ⟨pre,post,e⟩ := pair_in_column d l
  obtain ⟨a,x,z,b,cs,w,r,_⟩ := group d fine l
  have len := congrArg List.length w
  simp only [window,List.length_drop,line_length,idx d pre _ _ e,e,List.length_append,
    List.length_cons] at len
  cases post with
  | nil => simp at len; omega
  | cons v post =>
    let t := pre.map (mark d)
    let A := prior t
    let X := next t
    let Z := X+1
    let Y := Z+1
    let B := Y+1
    have ord : 1 < A ∧ A < X := bounds t
    have np : Sequence.num d (.P l) = X := number d pre _ _ e
    have nq : Sequence.num d (.Q l) = Z := by
      rw [number d (pre++[.P l]) (v::post) _ (by simpa using e),
        List.map_append,List.map_singleton,next_step]
      rfl
    have ny : Sequence.num d (.Y l) = Y := by
      have eo : Sequence.order d = (pre.flatMap (emit d) ++ [.P l]) ++ .Q l::.Y l::
          ((v::post).flatMap (emit d)) := by
        rw [← (schedule d).2,e,List.flatMap_append]
        simp [emit]
      rw [follower d _ _ _ _ eo,nq]
    have ha : vertex d p q A = samplePoint a := by
      rw [show A = prior (pre.map (mark d)) from rfl,preceding d pre _ e,← idx d pre _ _ e]
      change samplePoint ((window d p q (.P l)).headD (0,0)) = _
      rw [w]; rfl
    have sx : point d p q (.P l) = samplePoint x := by
      change samplePoint (source d p q (.P l)) = _
      rw [source,w]; rfl
    have sz : point d p q (.Q l) = samplePoint z := by
      change samplePoint (source d p q (.Q l)) = _
      rw [source,r]; rfl
    have hx : vertex d p q X = samplePoint x := by rw [← np,decode,sx]
    have hz : vertex d p q Z = samplePoint z := by rw [← nq,decode,sz]
    have hy : vertex d p q Y = point d p q (.Y l) := by rw [← ny,decode]
    have hb : vertex d p q B = samplePoint b := by
      have h := read_next d (pre++[.P l]) post (.Q l) v (by simpa using e) x z b cs r
      rw [List.map_append,List.map_singleton,next_step] at h
      exact h
    have hv := following_plain d (pre++[.P l]) post (.Q l) v (by simpa using e) (by simp)
    have flags := (schedule d).1.symm
    rw [e,List.map_append,List.map_cons,List.map_cons,List.map_cons,hv] at flags
    change false::Sequence.flags d = t ++ false::true::false::post.map (mark d) at flags
    have flags' : false::Sequence.flags d = (t++[false]) ++ true::false::post.map (mark d) :=
      by simpa using flags
    have pr : prior (t++[false]) = X := prior_append t false
    have ne : next (t++[false]) = Z := by rw [next_step]; rfl
    unfold Indexed
    rw [np,nq,ny]
    constructor
    · refine ⟨_,[A,0,Y,Z,1],ColumnStars.upper flags (a:=A) (x:=X) (z:=Z) (y:=Y)
        rfl rfl rfl rfl,by simp; omega,?_,?_⟩
      · repeat' first | apply Fan.cons | exact Fan.nil | unfold sector; first | exact .inl rfl |
          exact .inr (.inl rfl) | exact .inr (.inr rfl)
      · simp [triangle,left,right,ha,hx,hz,hy,star,w,Stars.upper]
    constructor
    · refine ⟨_,[X,Y,0,B,1],ColumnStars.lower flags' (y:=Y) (b:=B) pr ne rfl rfl,by simp; omega,?_,?_⟩
      · repeat' first | apply Fan.cons | exact Fan.nil | unfold sector; first | exact .inl rfl |
          exact .inr (.inl rfl) | exact .inr (.inr rfl)
      · simp [triangle,left,right,hx,hz,hy,hb,star,r,Stars.lower]
    · refine ⟨_,[0,Z,X],ColumnStars.extra flags' (y:=Y) pr ne rfl,by simp; omega,?_,?_⟩
      · repeat' first | apply Fan.cons | exact Fan.nil | unfold sector; first | exact .inl rfl |
          exact .inr (.inl rfl) | exact .inr (.inr rfl)
      · simp [triangle,left,hx,hz,hy,star,sx,sz,Stars.extraStar]

theorem indexed (fine : Precision d p q L) (v : Point d) (mem : v ∈ Sequence.order d) :
    Indexed d p q v := by
  cases v with
  | P l => exact (split_indexed d fine l).1
  | Q l => exact (split_indexed d fine l).2.1
  | Y l => exact (split_indexed d fine l).2.2
  | _ => exact ordinary_indexed d fine _ (List.mem_filter.mpr ⟨mem,rfl⟩) rfl (by simp) rfl

end
end Bridge.Chain.Patch
