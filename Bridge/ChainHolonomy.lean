import Bridge.ChainPatch
import ConvexUnfolding.Nets.Fibers.StrainDecomposition

namespace Bridge.Chain.Holonomy
open ConvexUnfolding TriangleSemantics PlaneRigidity RationalTreeDevelopment
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib.Hol
open ConvexUnfolding.SectionJ.Fib
open ConvexUnfolding.RationalArea (Q3)
open Lean.Grind

private theorem turns (f : Nat → Point Rat) (l r : List Nat) :
    ((((l.map f).zip (r.map f)).map fun t => Stars.turn t.1 t.2).sum) =
      psum (l.zip r) (fun q => Stars.turn (f q.1) (f q.2)) := by
  induction l generalizing r with
  | nil => rfl
  | cons x xs ih =>
    cases r with
    | nil => rfl
    | cons y ys =>
      simp only [List.map_cons,List.zip_cons_cons,List.sum_cons,psum,ih]

private theorem cycle_sum (g : Nat → Point Rat) (lf : Nat → Nat → Nat)
    (v : Nat) (ns : List Nat) (cyc : Cyclic lf v ns) :
    lsum ns (fun w => det (g (lf w v)) (g (lf v w))/2) =
      Stars.cycle (ns.map fun w => g (lf v w)) := by
  let f := fun w => g (lf v w)
  have rot : Stars.rotate (ns.map f) = (rot1 ns).map f := by
    cases ns <;> simp [Stars.rotate,rot1]
  rw [Stars.cycle,rot,turns,← lsum_rot1 ns,← psum_zip_snd ns (rot1 ns) (rot1_length ns).symm]
  apply psum_congr
  intro r hr
  change det (g (lf r.2 v)) (g (lf v r.2))/2 = _
  rw [cyc r hr]
  rfl

variable (pt : Nat → Q3) (id : Nat → Fin 3 → Nat)
  (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat)

def pos (v : Nat) := Faces.xy (pt v)
def height (i : Nat) (k : Fin 3) := (pt (id i k)).z
def tri (i : Nat) : Triangle Rat := ⟨pos pt (id i 0),pos pt (id i 1),pos pt (id i 2)⟩
def face (i : Nat) : Stars.Face := (pt (id i 0),pt (id i 1),pt (id i 2))
def g (i : Nat) := Stars.grad (face pt id i)
def ω (i : Nat) := strainRotation (tri pt id i) (fun k => u i (id i k)) (g pt id i)

private theorem at_corner (i : Nat) (k : Fin 3) :
    corner (tri pt id i) k = pos pt (id i k) := by
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl|rfl|rfl <;> rfl

theorem equation (i : Nat) (nd : Nondegenerate (tri pt id i)) (k l : Fin 3) :
    dot (g pt id i) (sub (pos pt (id i l)) (pos pt (id i k))) =
      height pt id i l-height pt id i k := by
  have inc := Faces.incidence (pt (id i 0)) (pt (id i 1)) (pt (id i 2)) nd
  have from0 (j : Fin 3) :
      dot (g pt id i) (sub (pos pt (id i j)) (pos pt (id i 0))) =
        height pt id i j-height pt id i 0 := by
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl|rfl|rfl
    · simp only [dot,sub]; grind only
    · exact inc.1
    · exact inc.2
  have a := from0 k
  have b := from0 l
  simp only [dot,sub] at a b ⊢
  grind only

def strain (i : Nat) := ∀ k l,
  2*dot (sub (pos pt (id i l)) (pos pt (id i k))) (sub (u i (id i l)) (u i (id i k))) =
    (height pt id i l-height pt id i k)*(height pt id i l-height pt id i k)

theorem decompose (i : Nat) (nd : Nondegenerate (tri pt id i)) (s : strain pt id u i)
    (k l : Fin 3) :
    let e := sub (pos pt (id i l)) (pos pt (id i k))
    sub (u i (id i l)) (u i (id i k)) =
      add (smul (dot (g pt id i) e/2) (g pt id i)) (smul (ω pt id u i) (J e)) := by
  have h := face_strain_difference (tri pt id i) (fun k => u i (id i k))
    (height pt id i) (g pt id i) nd
    (by intro j t; rw [at_corner,at_corner]; exact s j t)
    (by intro j t; rw [at_corner,at_corner]; exact equation pt id i nd j t) k l
  rw [at_corner,at_corner] at h
  exact h

def ring (v : Nat) (ns : List Nat) := ns.map fun w => face pt id (lf v w)

theorem from_field (v : Nat) (ns : List Nat) (cyc : Cyclic lf v ns)
    (sqne : ∀ w ∈ ns, sq (sub (pos pt w) (pos pt v)) ≠ 0)
    (valid : ∀ w ∈ ns, ∀ i, (i = lf v w ∨ i = lf w v) →
      Nondegenerate (tri pt id i) ∧ strain pt id u i ∧
      ∃ k l, id i k = v ∧ id i l = w) :
    kap (pos pt) u lf v ns = Stars.value (ring pt id lf v ns) := by
  have along (w : Nat) (hw : w ∈ ns) (i : Nat) (hi : i = lf v w ∨ i = lf w v) :
      dot (g pt id i) (sub (pos pt w) (pos pt v)) = (pt w).z - (pt v).z := by
    obtain ⟨nd,_,k,l,hk,hl⟩ := valid w hw i hi
    have h := equation pt id i nd k l
    rw [height,height,hk,hl] at h
    exact h
  have component (w : Nat) (hw : w ∈ ns) (i : Nat) (hi : i = lf v w ∨ i = lf w v) :
      sub (u i w) (u i v) = add
        (smul (dot (g pt id i) (sub (pos pt w) (pos pt v))/2) (g pt id i))
        (smul (ω pt id u i) (J (sub (pos pt w) (pos pt v)))) := by
    obtain ⟨nd,s,k,l,hk,hl⟩ := valid w hw i hi
    have h := decompose pt id u i nd s k l
    rw [hk,hl] at h
    exact h
  rw [kap_gradient _ _ _ _ _ cyc (g pt id) (ω pt id u) sqne component
    (fun w hw => (along w hw _ (.inl rfl)).trans (along w hw _ (.inr rfl)).symm)]
  rw [cycle_sum _ _ _ _ cyc,Stars.value,ring,List.map_map]
  rfl

end Bridge.Chain.Holonomy
