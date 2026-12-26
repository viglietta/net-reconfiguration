import Bridge.ChainTotals

namespace Bridge.Chain
open SingleCut Plan Padded ConvexUnfolding.SectionC
open DyadicBounds SourcePlacement SourceReferenceGradients
open Lean.Grind
noncomputable section
variable {ι : Type} (d : Problem ι) {p q L : Nat}

def ordinate (p : Nat) (v : Point d) := centerY-(index d v:Rat)*radius p

def pos (p : Nat) : Point d → ExtraAngle.Vec
  | .Y l => ExtraAngle.extra (ordinate d p (.P l)) (ordinate d p (.Q l))
  | v => ExtraAngle.column (ordinate d p v)

private theorem occurs {X : Type} (ps : List X) (gs : List (List X))
    (g : List X) (mem : g ∈ gs) :
    ∃ a b, Sequence.interleave ps gs = a ++ g ++ b := by
  induction gs generalizing ps with
  | nil => contradiction
  | cons v vs ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · cases ps with
      | nil => exact ⟨[],vs.flatten,rfl⟩
      | cons p ps => exact ⟨[p],Sequence.interleave ps vs,rfl⟩
    · cases ps with
      | nil =>
        obtain ⟨a,b,e⟩ := ih [] h
        have eq : Sequence.interleave [] vs = vs.flatten := by cases vs <;> rfl
        rw [eq] at e
        exact ⟨v ++ a,b,by simp [Sequence.interleave,e]⟩
      | cons p ps =>
        obtain ⟨a,b,e⟩ := ih ps h
        exact ⟨p::(v++a),b,by simp [Sequence.interleave,e]⟩

theorem pair_in_column (l : ι × Bool) :
    ∃ a b, column d = a ++ (Vertex.P l :: Vertex.Q l :: b) := by
  have mem : [Vertex.P l, Vertex.Q l, Vertex.Y l] ∈ Sequence.groups d :=
    List.mem_append_left _ (List.mem_map.mpr ⟨l,d.label_mem l,rfl⟩)
  obtain ⟨a,b,e⟩ := occurs (pads d) _ _ mem
  refine ⟨.first :: a.filter (onColumn d),b.filter (onColumn d) ++ [.last],?_⟩
  simp only [column,Sequence.order,Sequence.middle,e,List.filter_append,List.filter_cons,
    onColumn,ite_true,Bool.false_eq_true,ite_false,List.filter_nil,List.cons_append,List.nil_append,
    List.append_assoc]

theorem consecutive (l : ι × Bool) : index d (.Q l) = index d (.P l) + 1 := by
  classical
  have nd : (column d).Nodup := (List.nodup_cons.mp
    (List.nodup_cons.mp (Sequence.full d)).2).2.filter _
  obtain ⟨a,b,e⟩ := pair_in_column d l
  rw [e,List.nodup_append] at nd
  have p : Vertex.P l ∉ a := fun h => nd.2.2 _ h _ (by simp) rfl
  have u : Vertex.Q l ∉ a := fun h => nd.2.2 _ h _ (by simp) rfl
  unfold index
  rw [e,List.idxOf_append,List.idxOf_append]
  simp [u,p,List.idxOf_cons]
  omega

theorem split_gap (l : ι × Bool) :
    ordinate d p (.P l) - ordinate d p (.Q l) = radius p := by
  rw [ordinate,ordinate,consecutive,Rat.natCast_add,Rat.natCast_ofNat]
  grind only

theorem split_mass (l : ι × Bool) :
    let x := ordinate d p (.P l)
    let z := ordinate d p (.Q l)
    let ρ := Split.lift x z (unit d) p
    Split.charge x z ρ = extraMass d p ∧ ExtraAngle.beta x z * Split.charge x z ρ = extraLoss d p := by
  intro x z ρ
  obtain ⟨k,b⟩ := translation d (p:=p) (split_gap d l)
  exact ⟨k,by rw [show ExtraAngle.beta x z = _ from b,show Split.charge x z ρ = _ from k]; rfl⟩

private theorem near (fine : Precision d p q L) (v : Point d) :
    centerY-radius q/4 ≤ ordinate d p v ∧ ordinate d p v ≤ centerY := by
  classical
  have lim : index d v ≤ (column d).length := List.idxOf_le_length
  have a : index d v ≤ 2^(2*count d) :=
    Nat.le_trans lim (Nat.le_trans (size d) (Nat.le_trans (by omega : count d ≤ 2*count d)
      (Nat.le_of_lt Nat.lt_two_pow_self)))
  have pr := fine.fine
  have b := Chain.fine (p:=p-q) (by omega) a
  have mul := Rat.mul_le_mul_of_nonneg_left b (radius_nonneg q)
  have eq : radius q*radius (p-q) = radius p := by
    rw [← radius_plus, Nat.add_sub_of_le (by omega : q ≤ p)]
  rw [← Rat.mul_assoc,Rat.mul_comm (radius q),Rat.mul_assoc,eq] at mul
  have le := Rat.mul_le_mul_of_nonneg_left (show radius 1000 ≤ 1/4 by decide +kernel)
    (radius_nonneg q)
  have lo := Rat.mul_nonneg (show 0 ≤ (index d v:Rat) from Rat.natCast_nonneg) (radius_nonneg p)
  unfold ordinate
  grind

private theorem close {a b r : Rat} (rp : 0 < r)
    (ab : -r/2 ≤ a ∧ a ≤ r/2) (bb : -r/2 ≤ b ∧ b ≤ r/2) :
    a*a + b*b ≤ r*r := by
  have u := Rat.mul_nonneg (show 0 ≤ r/2-a by grind) (show 0 ≤ r/2+a by grind)
  have v := Rat.mul_nonneg (show 0 ≤ r/2-b by grind) (show 0 ≤ r/2+b by grind)
  have := Rat.mul_pos rp rp
  grind

theorem distance (fine : Precision d p q L) (v : Point d) :
    let u := pos d p v
    (u.1-1/2)*(u.1-1/2) + (u.2-centerY)*(u.2-centerY) ≤ radius q*radius q := by
  intro u
  have rp := radius_pos q
  have near' := near d fine v
  apply close rp
  case ab =>
    have le := radius_mono q p (by have := fine.fine; omega)
    have pos' := radius_pos p
    unfold u
    cases v <;> first
      | change -(radius q)/2 ≤ 1/2-1/2 ∧ 1/2-1/2 ≤ radius q/2; grind
      | rw [pos,(ExtraAngle.projection _ _).1,split_gap]; grind
  case bb =>
    unfold u
    cases v with
    | Y l =>
      have x := near d fine (.P l)
      have z := near d fine (.Q l)
      have y := fixed_center_bounds.1
      have u0 : centerY ≤ 1/4 := by decide +kernel
      have u1 := radius_mono q p (by have := fine.fine; omega)
      have h0 := radius_pos p
      have h1 := radius_le_one p
      let s := ordinate d p (.P l) + ordinate d p (.Q l)
      have hi := Rat.mul_le_mul_of_nonneg_left (show s ≤ 2*centerY by unfold s; grind only)
        (show 0 ≤ 1-radius p/4 by grind)
      have lo := Rat.mul_le_mul_of_nonneg_left (show 2*centerY-radius q/2 ≤ s by unfold s; grind)
        (show 0 ≤ 1-radius p/4 by grind)
      have h2 := Rat.mul_le_mul_of_nonneg_left u0 (Rat.le_of_lt h0)
      have h3 := Rat.mul_pos h0 rp
      have h4 := Rat.mul_pos h0 y
      rw [pos,(ExtraAngle.projection _ _).2,split_gap]
      unfold s at lo hi
      grind
    | _ => simp only [pos,ExtraAngle.column]; grind

private theorem entry {V : Type} [DecidableEq V] (p : Nat) (f : V → Rat)
    (v : V) (vs : List V) (hv : v ∈ vs) (y : Rat) :
    ∃ xs, (grid p y (vs.map f)).drop (vs.idxOf v) =
       (y - (vs.idxOf v:Rat)*radius p,f v)::xs := by
  induction vs generalizing y with
  | nil => contradiction
  | cons a vs ih =>
    rw [List.map_cons,grid,List.idxOf_cons]
    by_cases eq : a = v
    · subst a
      refine ⟨grid p (y-radius p) (vs.map f),?_⟩
      simp; grind
    · have mem : v ∈ vs := (List.mem_cons.mp hv).resolve_left (Ne.symm eq)
      obtain ⟨xs,e⟩ := ih mem (y-radius p)
      exact ⟨xs,by simp [eq,e]; grind⟩

theorem suffix (v : Point d) (hv : v ∈ column d) :
    ∃ xs, (provisional d p).drop (index d v) =
      (ordinate d p v,targetMass d v)::xs ∧
      preliminary d p v = coefficient p (ordinate d p v,targetMass d v) xs := by
  classical
  obtain ⟨xs,e⟩ := entry p (targetMass d) v (column d) hv centerY
  change (provisional d p).drop (index d v) = (ordinate d p v,targetMass d v)::xs at e
  exact ⟨xs,e,by rw [preliminary,e]⟩

open SourceReferenceCurvature

private theorem run (p : Nat) (z : Rat) (a : Sample) (ys : List Sample)
    (ord : YOrder a ys) (i : Nat) (x : Sample) (xs : List Sample) (e : ys.drop i = x::xs) :
    ∃ prev b ps, (a::draw p z a ys).drop i = prev::b::ps ∧ b.1 = x.1 ∧
      curvatureAt prev b ps = z*z*coefficient p x xs := by
  induction i generalizing a ys with
  | zero =>
    rw [List.drop_zero] at e
    subst ys
    let b := lift a x.1 (z*c p (x::xs))
    exact ⟨a,b,draw p z b xs,rfl,rfl,realized _ _ _ _ _
      (yorder_positive _ _ ord.2) ord.1 ord.2⟩
  | succ i ih =>
    cases ys with
    | nil => simp at e
    | cons y tail =>
      rw [List.drop_succ_cons] at e
      let b := lift a y.1 (z*c p (y::tail))
      have o : YOrder b tail := by cases tail <;> exact ord.2
      exact ih b tail o e

theorem computed (fine : Precision d p q L) (z : Rat) (v : Point d) (hv : v ∈ column d) :
    ∃ prev b ps, ((rootY,0)::samples d p z).drop (index d v) = prev::b::ps ∧
      b.1 = ordinate d p v ∧ curvatureAt prev b ps = z*z*preliminary d p v := by
  obtain ⟨xs,e,h⟩ := suffix d (p:=p) v hv
  have ord := (budget d (p:=p) fine.two (by have := fine.fine; omega)).1
  rw [h]
  exact run p z _ _ ord _ _ _ e

end
end Bridge.Chain
