import Bridge.ChainSchedule
import Bridge.BitSize

namespace Bridge.Correct
open SingleCut ConvexUnfolding RationalArea SpatialDevelopmentCertificate
open SectionC SourceReferenceGradients SourcePlacement SourceCurvatureCycle
open Padded (Point)

structure Line where
  m : Rat
  c : Rat

def through (a x : Sample) : Line :=
  let g := edgeGradient a x
  ⟨-g.2, -g.1/2⟩

def base (x : Sample) : Line := ⟨x.2/x.1,0⟩

def joint (t : Rat) (g h : Line) :=
  LineCorrection.meet t g.m g.c h.m h.c

def Line.atY (g : Line) (t y : Rat) := LineCorrection.pt t g.m g.c y

def junction (t : Rat) (a x b : Sample) : Q3 :=
  let g := through a x
  g.atY t (joint t g (through x b))

def link (t : Rat) (a x : Sample) (previous current : Q3) :=
  let g := through a x
  LineCorrection.fanArea t g.m g.c current.y previous.y

def squeeze (t : Rat) (r : Q3) : Q3 := ⟨r.x,r.y,t*r.z⟩

def split (t : Rat) (a x : Sample) (previous current reference : Q3) : Apex.Input :=
  BitSize.fromPoint ⟨origin,current,previous⟩ (link t a x previous current) (squeeze t reference)

theorem incidence (a x : Sample) (h : a.1 ≠ x.1) :
    (through a x).m*a.1+(through a x).c = a.2 ∧
    (through a x).m*x.1+(through a x).c = x.2 := by
  obtain ⟨ea,ex⟩ := edgeGradient_incidence a x h
  simp only [through]
  grind

theorem terminal (x : Sample) : through x (0,0) = base x := by
  simp only [through,base,edgeGradient,Rat.mul_zero,Rat.neg_zero]
  congr 1 <;> simp only [Rat.div_def] <;> grind

theorem root (t : Rat) (x : Sample) (h : rootY ≠ x.1) :
    (through (rootY,0) x).atY t rootY = samplePoint (rootY,0) := by
  have e := (incidence (rootY,0) x h).1
  rw [Line.atY,LineCorrection.pt,LineCorrection.root_fixed _ _ _ _ e]
  rfl

noncomputable section
variable {ι : Type} (d : Problem ι) (p q : Nat) (t : Rat)

def spine (v : Point d) : Q3 :=
  let win := Chain.Patch.window d p q v
  junction t (win.headD (0,0)) ((win.drop 1).headD (0,0)) ((win.drop 2).headD (0,0))

def apex (l : ι × Bool) : Apex.Input :=
  split t (Chain.Patch.source d p q (.P l)) (Chain.Patch.source d p q (.Q l))
    (spine d p q t (.P l)) (spine d p q t (.Q l)) (Chain.Patch.point d p q (.Y l))

def point : Point d → Q3
  | .left => origin
  | .right => port
  | .Y l => (apex d p q t l).tip
  | v => spine d p q t v

def vertex (i : Nat) :=
  if i = 2 then samplePoint (rootY,0)
  else point d p q t ((Sequence.names d).getD (if i < 2 then i else i-1) .left)

def positions (outside : Nat → Q3) (i : Nat) :=
  if i < 3+Padded.count d then vertex d p q t i else outside i

theorem on_column (v : Point d) (hv : v ∈ Chain.column d) :
    point d p q t v = spine d p q t v := by
  obtain ⟨mem,col⟩ := List.mem_filter.mp hv
  have nd := Sequence.full d
  have nl := (List.nodup_cons.mp nd).1
  have nr := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  cases v with
  | left => exact False.elim (nl (List.mem_cons_of_mem _ mem))
  | right => exact False.elim (nr mem)
  | Y => contradiction
  | _ => rfl

theorem decode (v : Point d) :
    vertex d p q t (Sequence.num d v) = point d p q t v := by
  have k : (if Sequence.num d v < 2 then Sequence.num d v else Sequence.num d v-1) =
      Sequence.rank d v := by
    unfold Sequence.num
    dsimp only
    split
    · rfl
    · split <;> omega
  rw [vertex,ite_eq_right (Sequence.skip d v),k,List.getD,List.getElem?_eq_getElem
    (Sequence.valid_rank d v),Sequence.recover]
  rfl

end
end Bridge.Correct
