import Bridge.ChainStars

namespace Bridge.Chain.Patch
open SingleCut Plan Padded ConvexUnfolding.SectionC
open SourcePlacement SourceReferenceGradients SourceReferenceCurvature DyadicBounds
open ConvexUnfolding.RationalArea (Q3)
open SourceCurvatureCycle (origin port)
open Lean.Grind

noncomputable section
variable {ι : Type} (d : Problem ι) {p q L : Nat}

def scale (q : Nat) := 1 - radius q
def line (p q : Nat) := (rootY,0)::samples d p (scale q)
def window (p q : Nat) (v : Point d) := (line d p q).drop (index d v)
def source (p q : Nat) (v : Point d) : Sample :=
  ((window d p q v).drop 1).headD (0,0)

def rise (p q : Nat) (l : ι × Bool) :=
  scale q * Split.lift (ordinate d p (.P l)) (ordinate d p (.Q l)) (unit d) p

def point (p q : Nat) : Point d → Q3
  | .left => origin
  | .right => port
  | .Y l => Faces.tip (source d p q (.P l)) (source d p q (.Q l)) (rise d p q l)
  | v => samplePoint (source d p q v)

private theorem ord_drop (xs ys : List Sample) (s a : Sample)
    (o : YOrder s xs) (n : Nat) (e : (s::xs).drop n = a::ys) : YOrder a ys := by
  induction n generalizing s xs with
  | zero =>
    rw [List.drop_zero,List.cons.injEq] at e
    rw [← e.1,← e.2]
    exact o
  | succ n ih =>
    cases xs with
    | nil => simp at e
    | cons x xs => exact ih xs x o.2 (by rw [List.drop_succ_cons] at e; exact e)

theorem read (fine : Precision d p q L) (v : Point d) (hv : v ∈ column d) :
    ∃ a b cs, window d p q v = a::b::cs ∧
      b.1 = ordinate d p v ∧ YOrder a (b::cs) ∧
      curvatureAt a b cs = scale q*scale q*preliminary d p v := by
  obtain ⟨a,b,cs,e,y,k⟩ := computed d fine (scale q) v hv
  have ord := (budget d (p:=p) fine.two (by have := fine.fine; omega)).1
  exact ⟨a,b,cs,e,y,ord_drop _ _ _ _ (ordered p (scale q) _ _ ord) _ e,k⟩

theorem on_line (fine : Precision d p q L) (v : Point d) (hv : v ∈ column d) :
    (source d p q v).1 = ordinate d p v := by
  obtain ⟨a,b,cs,e,y,_⟩ := read d fine v hv
  rw [source,e]
  exact y

private theorem members (l : ι × Bool) : Vertex.P l ∈ column d ∧ Vertex.Q l ∈ column d := by
  obtain ⟨a,b,e⟩ := pair_in_column d l
  rw [e]
  simp

theorem projection (fine : Precision d p q L) (v : Point d) (h : v ∈ Sequence.order d) :
    Faces.xy (point d p q v) = pos d p v := by
  have col (c : onColumn d v) := on_line d fine v (List.mem_filter.mpr ⟨h,c⟩)
  have nd := Sequence.full d
  have nl := (List.nodup_cons.mp nd).1
  have nr := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  cases v with
  | left => exact False.elim (nl (List.mem_cons_of_mem _ h))
  | right => exact False.elim (nr h)
  | Y l =>
    change ExtraAngle.extra (source d p q (.P l)).1 (source d p q (.Q l)).1 =
      ExtraAngle.extra (ordinate d p (.P l)) (ordinate d p (.Q l))
    rw [on_line d fine _ (members d l).1,on_line d fine _ (members d l).2]
  | _ =>
    simp only [Faces.xy,point,samplePoint,pos,ExtraAngle.column,col rfl]

private theorem before_last (l : ι × Bool) : index d (.Q l) < index d .last := by
  classical
  have nd : (column d).Nodup := (List.nodup_cons.mp
    (List.nodup_cons.mp (Sequence.full d)).2).2.filter _
  let vs := Vertex.first :: (Sequence.middle d).filter (onColumn d)
  have eq : column d = vs ++ [.last] := by
    simp [column,Sequence.order,vs,onColumn,List.filter_cons]
  have hq := (members d l).2
  rw [eq] at hq nd
  have hn : Vertex.last ∉ vs := fun h =>
    (List.nodup_append.mp nd).2.2 _ h _ (by simp) rfl
  have hm : Vertex.Q l ∈ vs := by simpa using hq
  unfold index
  rw [eq,List.idxOf_append,List.idxOf_append]
  simp [hn,hm,List.idxOf_lt_length_iff.mpr hm]

theorem group (fine : Precision d p q L) (l : ι × Bool) :
    ∃ a x z b cs,
      window d p q (.P l) = a::x::z::b::cs ∧
      window d p q (.Q l) = x::z::b::cs ∧
      x.1 = ordinate d p (.P l) ∧ z.1 = ordinate d p (.Q l) ∧
      YOrder a (x::z::b::cs) ∧
      curvatureAt a x (z::b::cs) = scale q*scale q*preliminary d p (.P l) ∧
      curvatureAt x z (b::cs) = scale q*scale q*preliminary d p (.Q l) := by
  obtain ⟨a,x,xs,e,hx,ox,kx⟩ := read d fine _ (members d l).1
  obtain ⟨x',z,zs,f,hz,_,kz⟩ := read d fine _ (members d l).2
  have link : window d p q (.Q l) = (window d p q (.P l)).drop 1 := by
    rw [window,window,List.drop_drop,consecutive]
  rw [link,e,List.drop_succ_cons,List.drop_zero,List.cons.injEq] at f
  obtain ⟨rfl,rfl⟩ := f
  cases zs with
  | nil =>
    have last : Vertex.last ∈ column d := by simp [column,Sequence.order,onColumn]
    obtain ⟨u,v,vs,left,_⟩ := read d fine _ last
    have top : window d p q (.Q l) = [x,z] := by rw [link,e]; rfl
    have a1 := congrArg List.length top
    have a2 := congrArg List.length left
    simp only [window,List.length_drop,List.length_cons,List.length_nil] at a1 a2
    have := before_last d l
    omega
  | cons b cs =>
    exact ⟨a,x,z,b,cs,e,by rw [link,e]; rfl,hx,hz,ox,kx,kz⟩

def regular : List Sample → List Stars.Face
  | a::b::c::_ => Stars.plain (samplePoint a) (samplePoint b) (samplePoint c)
  | [a,b] => Stars.terminal (samplePoint a) (samplePoint b)
  | _ => []

def star (p q : Nat) (v : Point d) : List Stars.Face :=
  match v with
  | .P l =>
    match window d p q v with
    | a::x::z::_ => Stars.upper (samplePoint a) (samplePoint x) (samplePoint z) (point d p q (.Y l))
    | _ => []
  | .Q l =>
    match window d p q v with
    | x::z::b::_ => Stars.lower (samplePoint x) (samplePoint z) (point d p q (.Y l)) (samplePoint b)
    | _ => []
  | .Y l => Stars.extraStar (point d p q (.P l)) (point d p q (.Q l)) (point d p q (.Y l))
  | _ => regular (window d p q v)

private theorem split_value (fine : Precision d p q L) (l : ι × Bool) :
    Stars.value (star d p q (.P l)) = κ d p q (.P l) ∧
    Stars.value (star d p q (.Q l)) = κ d p q (.Q l) ∧
    Stars.value (star d p q (.Y l)) = κ d p q (.Y l) := by
  obtain ⟨a,x,z,b,cs,e,f,hx,hz,ord,kx,kz⟩ := group d fine l
  have gap : x.1-z.1 = radius p := by rw [hx,hz,split_gap]
  have sm : radius p ≤ 1/4 := Rat.le_trans (radius_mono 2 p
    (by have := fine.fine; omega)) (by decide +kernel)
  have rp := radius_pos p
  have nz : x.1-z.1 ≠ 0 := by grind only
  have al : ExtraAngle.alpha x.1 z.1 ≠ 0 := by unfold ExtraAngle.alpha; grind only
  have be : ExtraAngle.beta x.1 z.1 ≠ 0 := by
    unfold ExtraAngle.beta ExtraAngle.alpha; grind only
  let ρ := rise d p q l
  have bill : Split.charge x.1 z.1 ρ = scale q*scale q*extraMass d p ∧
      ExtraAngle.beta x.1 z.1 * Split.charge x.1 z.1 ρ = scale q*scale q*extraLoss d p := by
    obtain ⟨m,n⟩ := split_mass d (p:=p) l
    rw [hx,hz,← m,← n]
    simp only [ρ,rise,Split.charge,Rat.div_def]
    grind only
  have sx : source d p q (.P l) = x := by rw [source,e]; rfl
  have sz : source d p q (.Q l) = z := by rw [source,f]; rfl
  have vy := Stars.extra_value x z ρ nz al be
  have vx := Stars.upper_value a x z (b::cs) ρ ord al be
  have vz := Stars.lower_value x z b cs ρ ord.2 al be
  rw [kx,bill.2] at vx
  rw [kz,bill.2] at vz
  rw [bill.1] at vy
  unfold ρ at vx vz vy
  simp only [star,e,f,point,sx,sz,vx,vz,vy,κ,before,onColumn,paired,ite_true,
    Bool.false_eq_true,ite_false,scale]
  grind only

private theorem regular_value (fine : Precision d p q L) (v : Point d)
    (mem : v ∈ Sequence.order d) (col : onColumn d v = true) (single : paired d v = false) :
    Stars.value (regular (window d p q v)) = κ d p q v := by
  obtain ⟨a,b,cs,e,_,ord,k⟩ := read d fine v (List.mem_filter.mpr ⟨mem,col⟩)
  simp only [e,κ,before,col,single,ite_true,Bool.false_eq_true,ite_false,
    show preliminary d p v - 0 = preliminary d p v by grind]
  cases cs with
  | nil => exact (Stars.terminal_value _ _ ord).trans k
  | cons c cs => exact (Stars.plain_value _ _ _ _ ord).trans k

theorem curvature (fine : Precision d p q L) (v : Point d) (mem : v ∈ Sequence.order d) :
    Stars.value (star d p q v) = κ d p q v := by
  cases v with
  | P l => exact (split_value d fine l).1
  | Q l => exact (split_value d fine l).2.1
  | Y l => exact (split_value d fine l).2.2
  | _ => exact regular_value d fine _ mem rfl rfl

end
end Bridge.Chain.Patch
