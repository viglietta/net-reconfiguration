import Bridge.BareSupport

namespace Bridge.Roof
open ConvexUnfolding SectionC SectionD SectionE RationalArea
open SourceReferenceGradients SourceCurvatureCycle SourceFanReferenceSupport
open PointwiseStellarAlgebra Chain Chain.Patch Lean.Grind
open SingleCut Plan Padded DyadicBounds
set_option maxHeartbeats 500000
noncomputable section
variable {ι : Type} (d : Problem ι) {p q L : Nat}
open SourcePlacement SourceReferenceCurvature SourceSlopeOrder

private theorem nonnegative {p : Nat} {xs : List Sample}
    (low : ∀ x ∈ xs, 6*radius p < x.1*x.2) : 0 ≤ moment xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have r := radius_pos p
    have t := low x (by simp)
    have h := ih (fun u hu => low _ (List.mem_cons_of_mem _ hu))
    rw [moment_cons]
    grind only

theorem reliefs {z : Rat} (hz : 0 < z) (a : Sample) (xs : List Sample)
    (order : YOrder a xs)
    (low : ∀ x ∈ xs, 6*radius p < x.1*x.2) (hi : moment xs ≤ 2) :
    PositiveReliefs a (draw p z a xs) := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    have yp := yorder_positive x xs order.2
    have low' := low x (by simp)
    have tail : ∀ x ∈ xs, 6*radius p < x.1*x.2 :=
      fun u hu => low _ (List.mem_cons_of_mem _ hu)
    obtain ⟨_,lo,hc,_⟩ := accuracy yp low' (nonnegative tail) hi
    have pos := Rat.mul_pos hz (show 0 < c p (x::xs) by grind only)
    have gap := order.1
    have lt : x.1/a.1 < 1 := (Rat.div_lt_iff (show 0 < a.1 by grind only)).mpr (by grind only)
    have inc := Rat.mul_pos (show 0 < 1-x.1/a.1 by grind only) pos
    let b := lift a x.1 (z*c p (x::xs))
    change 0 < birthRelief a b ∧ PositiveReliefs b (draw p z b xs)
    constructor
    · simp only [birthRelief,b,lift]
      grind only
    · have ht : YOrder b xs := by cases xs <;> exact order.2
      have r := radius_pos p
      rw [moment_cons] at hi
      exact ih _ ht tail (by grind only)

theorem ordinary_support (fine : Precision d p q L) :
    ∀ t ∈ faces (rootY,0) (samples d p (scale q)), VertexSupport t.facet (bare (line d p q)) := by
  have z := (compression d fine).1
  have prec : 1000+2*count d ≤ p := by have := fine.fine; omega
  obtain ⟨o,m,h⟩ := budget d fine.two prec
  obtain ⟨ord,curv,_⟩ := concrete d fine.two prec z
  have rise := reliefs z _ _ o m h
  exact reference_support _ _ ord rise (positive_curvatures_slope_order _ _ ord rise curv)

theorem plane_left (a b : Sample) (neq : a.1 ≠ b.1) :
    plane (samplePoint a,origin,samplePoint b) = (Face.left a b).facet := by
  simp only [plane,graph_left a b neq,Face.facet,leftGradient,Rat.neg_neg]

theorem plane_right (a b : Sample) (neq : a.1 ≠ b.1) :
    plane (port,samplePoint a,samplePoint b) = (Face.right a b).facet := by
  simp only [plane,graph_right a b neq,Face.facet,rightGradient,Rat.neg_neg]

theorem plane_bottom (a : Sample) :
    plane (origin,port,samplePoint a) = (Face.base a).facet := by
  simp only [plane,graph_base,Face.facet,leftGradient,terminalGradient,Rat.neg_neg,Rat.neg_zero]

theorem suffix_faces (a : Sample) (xs : List Sample) (n : Nat) (b : Sample) (ys : List Sample)
    (e : (a::xs).drop n = b::ys) : ∀ t ∈ faces b ys, t ∈ faces a xs := by
  induction n generalizing a xs with
  | zero =>
    simp only [List.drop_zero,List.cons.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact fun _ h => h
  | succ n ih =>
    cases xs with
    | nil => simp at e
    | cons x xs =>
      rw [List.drop_succ_cons] at e
      intro t h
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih x xs e t h))

def straight (p q : Nat) (t : Stars.Face) := VertexSupport (plane t) (bare (line d p q))

theorem unchanged (fine : Precision d p q L) (v : Point d) (h : v ∈ column d) :
    ∀ t ∈ regular (window d p q v), straight d p q t := by
  obtain ⟨a,b,cs,e,_,ord,_⟩ := read d fine v h
  have inherited (t : Face) (m : t ∈ faces a (b::cs)) :
      VertexSupport t.facet (bare (line d p q)) :=
    ordinary_support d fine t (suffix_faces (rootY,0) (samples d p (scale q))
      (index d v) a _ e t m)
  have neq := Rat.ne_of_gt ord.1
  have u : straight d p q (samplePoint a,origin,samplePoint b) := by
    rw [straight,plane_left _ _ neq]
    exact inherited _ (by simp [faces])
  have v' : straight d p q (port,samplePoint a,samplePoint b) := by
    rw [straight,plane_right _ _ neq]
    exact inherited _ (by simp [faces])
  rw [e]
  cases cs with
  | nil =>
    have w : straight d p q (origin,port,samplePoint b) := by
      rw [straight,plane_bottom]
      exact inherited _ (by simp [faces])
    simp [regular,Stars.terminal,u,v',w]
  | cons c cs =>
    have nx := Rat.ne_of_gt ord.2.1
    have w : straight d p q (samplePoint b,origin,samplePoint c) := by
      rw [straight,plane_left _ _ nx]
      exact inherited _ (by simp [faces])
    have k : straight d p q (port,samplePoint b,samplePoint c) := by
      rw [straight,plane_right _ _ nx]
      exact inherited _ (by simp [faces])
    simp [regular,Stars.plain,u,v',w,k]

end
end Bridge.Roof
