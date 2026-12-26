import Blooming.Compose
import Blooming.Seams

namespace NetSpace.Atlas
open Bloom Spatial
noncomputable section
set_option maxHeartbeats 500000
variable {n : Nat} (d : Solid n)

def place (s : Fin n → Time) (f : Fin (n+1)) : V → V :=
  d.action.place s (d.tree.path f)

theorem place_inj (s : Fin n → Time) (f : Fin (n+1)) : Function.Injective (place d s f) :=
  fun x y => (d.action.inject s _ x y).mp

def allFlat := time.rest (flat n)

theorem outside {a b x : V} (ha : Spatial.sq a = 1) (hb : Spatial.sq b = 1)
    (h : 0 < 1 + dot a b) (ax : dot a x = 0) (bx : dot b x < 0) :
    0 < dot a (turn (vector a b) 1 x) := by
  let y := turn (vector a b) 1 x
  have by0 : dot b y = 0 := by
    conv_lhs => lhs; rw [← normal ha hb h]
    exact (dot_turn _ _ _ _).trans ax
  have e : y - x = (1 + dot a b)⁻¹ • (dot a (y+x) • b - dot b (y+x) • a) := by
    have t := cayley (vector a b) 1 x
    rw [Equation,one_smul] at t
    exact t.trans (by rw [vector,left_scale,double_cross]; rfl)
  have k := congrArg (dot a) e
  change dot a a = 1 at ha
  rw [dot_minus, dot_right,dot_minus,dot_right,dot_right,dot_plus,dot_plus,ax,by0,ha] at k
  have m := congrArg (fun t : ℝ => (1+dot a b)*t) k
  simp only [mul_inv_cancel_left₀ h.ne'] at m
  change 0 < dot a y
  linarith

theorem separated (i : Fin n) {x y : V} (u : d.inside i.succ x)
    (v : d.inside (d.tree.parent i) y) (ne : i.succ ≠ d.tree.parent i) :
    place d allFlat i.succ x ≠ place d allFlat (d.tree.parent i) y := by
  intro eq
  rw [place, d.tree.step,Action.append] at eq
  have same : (d.hinge i).act 1 x = y := (d.action.inject _ _ _ _).mp eq
  have pos := outside (x:=x - d.pin i) (d.unit _) (d.unit _) (d.adjacent i)
    (by rw [dot_minus,u.1.2,d.child,sub_self])
    (by rw [dot_minus,d.parent]; exact sub_neg.mpr (u.2 _ ne.symm))
  have h := v.1.1 i.succ
  rw [← same,Hinge.act,Solid.hinge,dot_plus,d.child] at h
  exact (not_lt_of_ge h) (lt_add_of_pos_right _ pos)

def mix (a b c : ℝ) (u v w : V) := a • u + b • v + c • w

theorem act_mix (H : Hinge) (t a b c : ℝ) (e : a+b+c=1) (u v w : V) :
    H.act t (mix a b c u v w) = mix a b c (H.act t u) (H.act t v) (H.act t w) := by
  have m : mix a b c u v w - H.origin =
      mix a b c (u-H.origin) (v-H.origin) (w-H.origin) := by
    rw [show c = 1-(a+b) by linarith]
    ext <;> simp [mix] <;> ring
  simp only [Hinge.act,m]
  simp only [mix,turn_plus,turn_smul]
  rw [show c = 1-(a+b) by linarith]
  ext <;> simp <;> ring

theorem place_mix (s : Fin n → Time) (f : Fin (n+1)) (a b c : ℝ) (e : a+b+c=1)
    (u v w : V) : place d s f (mix a b c u v w) =
      mix a b c (place d s f u) (place d s f v) (place d s f w) := by
  unfold place
  induction d.tree.path f with
  | nil => rfl
  | cons i l ih =>
    change (d.hinge i).act (s i).val (d.action.place s l _) = _
    rw [ih, act_mix _ _ _ _ _ e]
    rfl

theorem place_dist (s : Fin n → Time) (f : Fin (n+1)) (u v : V) :
    Spatial.sq (place d s f u - place d s f v) = Spatial.sq (u-v) := by
  unfold place
  induction d.tree.path f with
  | nil => rfl
  | cons i l ih =>
    exact (Hinge.distance (d.hinge i) (s i).val _ _).trans ih

def z (a : V) : V := if 0 ≤ a.2.2 then (0,0,1) else (0,0,-1)
def rot := turn (vector (d.plane 0) (z (d.plane 0))) 1

theorem height {x : V} (h : dot (d.plane 0) x = d.offset 0) :
    dot (z (d.plane 0)) (rot d x) = d.offset 0 := by
  have unit : Spatial.sq (z (d.plane 0)) = 1 := by unfold z; split <;> norm_num [Spatial.sq,dot]
  have pos : 0 < 1 + dot (d.plane 0) (z (d.plane 0)) := by
    unfold z; split <;> simp [dot] <;> linarith
  have eq := dot_turn (vector (d.plane 0) (z (d.plane 0))) 1 (d.plane 0) x
  rw [normal (d.unit _) unit pos,h] at eq
  exact eq

def plot (f : Fin (n+1)) (u : V) : ℝ × ℝ :=
  let p := rot d (place d allFlat f u)
  (p.1,p.2.1)

theorem same_height {f g : Fin (n+1)} {u v : V} (p : d.onFace f u) (q : d.onFace g v) :
    (rot d (place d allFlat f u)).2.2 = (rot d (place d allFlat g v)).2.2 := by
  have eq : dot (z (d.plane 0)) (rot d (place d allFlat f u)) =
      dot (z (d.plane 0)) (rot d (place d allFlat g v)) :=
    (height d (d.coplanar ⟨f,u,p⟩)).trans (height d (d.coplanar ⟨g,v,q⟩)).symm
  unfold z at eq
  split at eq <;> simpa [dot] using eq

theorem contact {f g : Fin (n+1)} {u v : V} (p : d.onFace f u) (q : d.onFace g v) :
    plot d f u = plot d g v ↔ place d allFlat f u = place d allFlat g v := by
  constructor
  · intro h
    apply injective (vector (d.plane 0) (z (d.plane 0))) 1
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    exact Prod.ext e1 (Prod.ext e2 (same_height d p q))
  · intro h; simp only [plot,h]

theorem plot_metric {f : Fin (n+1)} {u v : V} (p : d.onFace f u) (q : d.onFace f v) :
    ((plot d f u).1 - (plot d f v).1)^2 + ((plot d f u).2 - (plot d f v).2)^2 = Spatial.sq (u-v) := by
  have iso : Spatial.sq (rot d (place d allFlat f u)-rot d (place d allFlat f v)) = Spatial.sq (u-v) :=
    (isometry _ _ _ _).trans (place_dist d _ _ _ _)
  rw [← iso]
  simp only [plot,Spatial.sq,dot,Prod.fst_sub,Prod.snd_sub,same_height d p q]
  ring

end
end NetSpace.Atlas
