import Bridge.ChainInput
import Bridge.ChainSplit

namespace Bridge.Chain
open SingleCut Plan Padded ConvexUnfolding.SectionC
open SourceReferenceGradients DyadicBounds SourcePlacement
open Lean.Grind

theorem radius_plus (a b : Nat) : radius (a+b) = radius a*radius b := by
  simp only [radius,power_add,Rat.div_def,Rat.inv_mul_rev,Rat.one_mul]
  grind only

theorem precision_bound {N p q T : Nat}
    (tp : 0 < T) (bound : T ≤ 2^(2*N)) (prec : q+1000+2*N ≤ p) :
    100*radius p < (centerY/2)*(radius q*(radius 600/(T:Rat))) := by
  have tb := Rat.natCast_pos.mpr tp
  have small := fine (p:=p-q) (by omega) bound
  have mul := Rat.mul_le_mul_of_nonneg_left small (radius_nonneg q)
  have eq : radius q*radius (p-q) = radius p := by
    rw [← radius_plus, Nat.add_sub_of_le (by omega : q ≤ p)]
  rw [← Rat.mul_assoc,Rat.mul_comm (radius q),Rat.mul_assoc,eq] at mul
  have strict : 100*radius 1000 < (centerY/2)*radius 600 := by decide +kernel
  have small' := Rat.mul_lt_mul_of_pos_left strict (radius_pos q)
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt tb)
  rw [Rat.mul_assoc (centerY/2),Rat.mul_assoc (radius q),Rat.div_mul_cancel (Rat.ne_of_gt tb)]
  grind only

theorem compress {r κ t : Rat} (pos : 0 < t) (rp : 0 < r) (small : r ≤ 1/4)
    (lo : t-r*t/2 ≤ κ) (hi : κ ≤ t+r*t/2) :
    0 < (1-r)*(1-r)*κ ∧ (1-3*r)*t ≤ (1-r)*(1-r)*κ ∧ (1-r)*(1-r)*κ ≤ t := by
  have rt := Rat.mul_pos rp pos
  have le := Rat.mul_le_mul_of_nonneg_right small (Rat.le_of_lt pos)
  have cp : 0 < κ := by grind
  have rr := Rat.mul_pos rp rp
  have a := Rat.mul_lt_mul_of_pos_right (show r < 1 by grind) rp
  have u := Rat.mul_le_mul_of_nonneg_right (show (1-r)*(1-r) ≤ 1-r by grind) (Rat.le_of_lt cp)
  have v := Rat.mul_le_mul_of_nonneg_right (show 1-2*r ≤ (1-r)*(1-r) by grind) (Rat.le_of_lt cp)
  have w := Rat.mul_le_mul_of_nonneg_left lo (show 0 ≤ 1-2*r by grind)
  have x := Rat.mul_le_mul_of_nonneg_left hi (show 0 ≤ 1-r by grind)
  have y := Rat.mul_pos rr pos
  grind

private theorem find_suffix {X : Type} [DecidableEq X] (p : Nat) (f : X → Rat)
    (v : X) (vs : List X) (hv : v ∈ vs) (y : Rat) :
    ∃ x xs, (grid p y (vs.map f)).drop (vs.idxOf v) = x::xs ∧ x.2 = f v := by
  induction vs generalizing y with
  | nil => contradiction
  | cons a vs ih =>
    rw [List.map_cons,grid,List.idxOf_cons]
    by_cases eq : a = v
    · subst a
      exact ⟨(y,f v),grid p (y-radius p) (vs.map f),by simp,rfl⟩
    · have mem : v ∈ vs := (List.mem_cons.mp hv).resolve_left (Ne.symm eq)
      simpa [eq,Ne.symm eq] using ih mem (y-radius p)

private theorem limits {p : Nat} (xs : List Sample) (all : ∀ x ∈ xs, 6*radius p < x.1*x.2)
    (i : Nat) :
    0 ≤ moment (xs.drop i) ∧ moment (xs.drop i) ≤ moment xs := by
  have r := radius_pos p
  have nonneg (zs : List Sample) (ok : ∀ x ∈ zs, 6*radius p < x.1*x.2) :
      0 ≤ moment zs := by
    induction zs with
    | nil => exact Rat.le_refl
    | cons x vs ih =>
      have h := ok x (by simp)
      have u := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz))
      rw [moment_cons]
      grind only
  induction xs generalizing i with
  | nil => simp [moment]
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨nonneg _ all,Rat.le_refl⟩
    | succ i =>
      obtain ⟨a,b⟩ := ih (fun v h => all v (List.mem_cons_of_mem _ h)) i
      have h := all x (by simp)
      rw [List.drop_succ_cons,moment_cons]
      exact ⟨a,by grind only⟩

noncomputable section
variable {ι : Type} (d : Problem ι)

def index (v : Point d) := by classical exact (column d).idxOf v

def preliminary (p : Nat) (v : Point d) : Rat :=
  match (provisional d p).drop (index d v) with
  | x::xs => coefficient p x xs
  | [] => 0

def extraMass (p : Nat) := Split.charge (radius p) 0 (Split.lift (radius p) 0 (unit d) p)

theorem translation {x z : Rat} {p : Nat} (gap : x-z = radius p) :
    Split.charge x z (Split.lift x z (unit d) p) = extraMass d p ∧
    ExtraAngle.beta x z = ExtraAngle.beta (radius p) 0 := by
  simp only [extraMass,Split.charge,Split.lift,Split.denom,ExtraAngle.beta,ExtraAngle.alpha,
    show radius p - 0 = radius p by grind only,gap,true_and]

def extraLoss (p : Nat) := ExtraAngle.beta (radius p) 0 * extraMass d p

def paired : Point d → Bool
  | .P _ | .Q _ => true
  | _ => false

def before (p : Nat) (v : Point d) :=
  if onColumn d v then preliminary d p v - (if paired d v then extraLoss d p else 0)
  else extraMass d p

def κ (p q : Nat) (v : Point d) := (1-radius q)*(1-radius q)*before d p v

def wanted (v : Point d) := (w d v:Rat)*unit d

theorem bound_T (two : 2 ≤ d.labels.length) : T d ≤ 2^(2*count d) := by
  rw [Nat.pow_mul]; exact Nat.le_of_lt (Padded.target d two)

theorem unit_le : unit d ≤ 1 := by
  have tp : 0 < T d := LoadScale.positive _ _ _
  have one := Rat.natCast_le_natCast.mpr (show 1 ≤ T d from tp)
  rw [Rat.natCast_ofNat] at one
  have le := radius_le_one 600
  unfold unit
  have tt := Rat.natCast_pos.mpr tp
  apply Rat.le_of_mul_le_mul_right _ tt
  rw [Rat.div_mul_cancel (Rat.ne_of_gt tt)]
  grind only

theorem split_estimates {p q : Nat} (two : 2 ≤ d.labels.length)
    (prec : q+1000+2*count d ≤ p) :
    unit d - radius q*unit d/2 ≤ extraMass d p ∧ extraMass d p ≤ unit d ∧
    0 ≤ unit d/2-extraLoss d p ∧ unit d/2-extraLoss d p < radius q*unit d/4 := by
  have tp : 0 < T d := LoadScale.positive _ _ _
  have sm := precision_bound tp (bound_T d two) prec
  change 100*radius p < centerY/2*(radius q*unit d) at sm
  have wp := unit_pos d
  have cl : centerY/2 ≤ 1 := by decide +kernel
  have rw' := Rat.mul_pos (radius_pos q) wp
  have mul := Rat.mul_le_mul_of_nonneg_right cl (Rat.le_of_lt rw')
  have y := Rat.mul_le_mul_of_nonneg_right (radius_le_one q) (Rat.le_of_lt wp)
  have low : 40*radius p < unit d := by grind only
  have hi := unit_le d
  have u := Split.rounded (x:=radius p) (z:=0) (by grind only : radius p - 0 = radius p)
    (by grind : radius p ≤ 1/4) low hi
  change _ ∧ 0 < extraMass d p ∧ extraMass d p ≤ unit d ∧ unit d-40*radius p < extraMass d p ∧
    0 ≤ unit d/2-extraLoss d p ∧ unit d/2-extraLoss d p < 21*radius p at u
  grind

theorem preliminary_close {p q : Nat} (two : 2 ≤ d.labels.length)
    (prec : q+1000+2*count d ≤ p) (v : Point d) (hv : v ∈ column d) :
    -(radius q*unit d/4) < preliminary d p v - targetMass d v ∧
    preliminary d p v - targetMass d v < radius q*unit d/4 := by
  classical
  obtain ⟨_,min,top⟩ := budget d (p:=p) two (by omega)
  obtain ⟨x,xs,eq,mass⟩ := find_suffix p (targetMass d) v (column d) hv centerY
  change (provisional d p).drop (index d v) = x::xs at eq
  have mem : x ∈ provisional d p :=
    List.mem_of_mem_drop (i:=index d v) (by rw [eq]; simp)
  have head := min x mem
  have lo := (limits _ min (index d v + 1)).1
  rw [← List.drop_drop,eq,List.drop_succ_cons,List.drop_zero] at lo
  have hi := (limits _ min (index d v)).2
  rw [eq] at hi
  have y := (grid_ordinate p centerY ((column d).map (targetMass d)) mem).1
  have c0 : radius 1000 < centerY/2 := by decide +kernel
  have len : ((column d).map (targetMass d)).length ≤ 2^(2*count d) := by
    rw [List.length_map]
    exact Nat.le_trans (size d) (Nat.le_trans (by omega : count d ≤ 2*count d)
      (Nat.le_of_lt Nat.lt_two_pow_self))
  have up := fine (p:=p) (by omega) len
  have cp := fixed_center_bounds.1
  have yp : 0 < x.1 := by grind
  have a := (accuracy yp head lo (Rat.le_trans hi top)).2.2.2
  have tp : 0 < T d := LoadScale.positive _ _ _
  have sm := precision_bound tp (bound_T d two) prec
  change 100*radius p < centerY/2*(radius q*unit d) at sm
  have b := Rat.mul_le_mul_of_nonneg_right (show centerY/2 ≤ x.1 by grind)
    (Rat.le_of_lt (Rat.mul_pos (radius_pos q) (unit_pos d)))
  unfold preliminary
  rw [eq,← mass]
  dsimp only
  constructor
  · apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt yp)
    grind
  · apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt yp)
    grind

private theorem half_relation (v : Point d) :
    targetMass d v = wanted d v + if paired d v then unit d/2 else 0 := by
  have tag : halfUnits d v = 2*w d v + (if paired d v then 1 else 0) := by
    cases v <;> rfl
  rw [targetMass,wanted,tag]
  split <;> simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] <;> grind

theorem pointwise {p q : Nat} (two : 2 ≤ d.labels.length)
    (prec : q+1000+2*count d ≤ p) (scale : 2 ≤ q)
    (v : Point d) (hv : v ∈ Sequence.order d) :
    0 < κ d p q v ∧ (1-3*radius q)*wanted d v ≤ κ d p q v ∧ κ d p q v ≤ wanted d v := by
  have yes : 0 < w d v := by
    have mem := (Sequence.order_perm d).mem_iff.mp hv
    rcases List.mem_cons.mp mem with rfl|h
    · exact Nat.lt_trans (B_pos d) (heavy d).1
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.lt_trans (B_pos d) (heavy d).2
    exact (rest_cost d v h).2.1
  have ge := Rat.natCast_le_natCast.mpr (show 1 ≤ w d v from yes)
  rw [Rat.natCast_ofNat] at ge
  have wp := unit_pos d
  have low : unit d ≤ wanted d v := by
    have h := Rat.mul_le_mul_of_nonneg_right ge (Rat.le_of_lt wp)
    rwa [Rat.one_mul] at h
  have pos : 0 < wanted d v := by grind only
  have rp := radius_pos q
  have small : radius q ≤ 1/4 := Rat.le_trans (radius_mono 2 q scale) (by decide +kernel)
  have up := Rat.mul_le_mul_of_nonneg_left low (Rat.le_of_lt rp)
  have rw' := Rat.mul_pos rp wp
  have cm := split_estimates d two prec
  have bounds : wanted d v-radius q*wanted d v/2 ≤ before d p v ∧
      before d p v ≤ wanted d v+radius q*wanted d v/2 := by
    unfold before
    split
    next main =>
      have eq := half_relation d v
      have e := preliminary_close d two prec v (List.mem_filter.mpr ⟨hv,main⟩)
      split <;> split at eq <;> grind
    next special =>
      have one : w d v = 1 := by cases v <;> first | contradiction | rfl
      have ew : wanted d v = unit d := by
        rw [wanted,one,Rat.natCast_ofNat,Rat.one_mul]
      rw [ew]
      grind
  exact compress pos rp small bounds.1 bounds.2

end
end Bridge.Chain
