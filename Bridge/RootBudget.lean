import Bridge.RootCut
import Bridge.ThirdRoot
import Bridge.RootMargin
import Bridge.LoadScale
import Bridge.Attachment

namespace Bridge.RootBudget
open ConvexUnfolding MaskAdapter SingleCut

variable {M : Mesh} {h : List Bool}

def Side (M : Mesh) (h : List Bool) (ν w : Rat) (B L : Nat) : Prop :=
  ∃ (score d E ε x y : Rat) (xs : List Nat) (κ dx dy : Nat → Rat),
    RootCut.Test M h w score ∧ 1/32 ≤ d ∧ E ≤ w/1000000 ∧
    0 ≤ ε ∧ 48*ν*ε ≤ w/1024 ∧ x*x+y*y ≤ 256 ∧
    (∀ i ∈ xs, 0 ≤ κ i) ∧ (∀ i ∈ xs, dx i*dx i + dy i*dy i ≤ ε*ε) ∧
    (L:Rat)*w-E/4 ≤ (xs.map κ).sum ∧ (xs.map κ).sum ≤ 3*ν ∧
    score ≤ ((B:Rat)*w+w/64)*d - (xs.map fun i => κ i * (d + x*dx i + y*dy i)).sum

theorem side {ν w : Rat} {B L : Nat} (mesh : MeshValid M)
    (route : RouteValid M h (traversal M h)) (hw : 0 < w) (over : B < L)
    (points : Side M h ν w B L) : Overlaps M h := by
  obtain ⟨score,d,E,ε,x,y,xs,κ,dx,dy,test,hd,he,ep,small,len,pos,near,mass,cap,hs⟩ := points
  have bound := RootMargin.aggregate xs κ (fun i => d+x*dx i+y*dy i)
    (d := d) (actual := (L:Rat)*w) (allowed := (B:Rat)*w) (E := E) (w := w)
    (show 0 ≤ d by grind only) ep pos
    (fun i hi => RootMargin.axis ep len (near i hi)) mass cap hs
  exact RootCut.overlap hw mesh route test (RootMargin.sides hw over hd he small bound)

def Top (M : Mesh) (h : List Bool) (ν w Δ : Rat) : Prop :=
  ∃ (score d E first rest : Rat), RootCut.Test M h w score ∧
    1/16 ≤ d ∧ E ≤ w/1000000 ∧ ν/2-E/4 ≤ first ∧ 0 ≤ rest ∧
    score ≤ (Δ+w/64)*d - (first*d + rest)

theorem first {ν w Δ : Rat} (mesh : MeshValid M)
    (route : RouteValid M h (traversal M h)) (hw : 0 < w)
    (budget : Δ ≤ ν/2^500) (unit : w ≤ ν/2^500)
    (points : Top M h ν w Δ) : Overlaps M h := by
  obtain ⟨score,d,E,k,rest,test,hd,he,mass,pos,hs⟩ := points
  exact RootCut.overlap hw mesh route test
    (RootMargin.third_first hw budget unit hd he mass pos hs)

theorem unit_bound (P A k : Nat) (ν : Rat) (hv : 0 < ν) :
    0 < ν/(LoadScale.T P A k:Rat) ∧ ν/(LoadScale.T P A k:Rat) ≤ ν/2^500 := by
  have ht : (0:Rat) < LoadScale.T P A k := Rat.natCast_pos.mpr (LoadScale.positive P A k)
  have big : (2:Rat)^500 ≤ LoadScale.T P A k := by exact_mod_cast LoadScale.large P A k
  have hp : (0:Rat) < 2^500 := Rat.pow_pos (by decide)
  constructor
  · have inv := SectionC.CircuitBounds.inverse_positive _ ht
    simpa only [Rat.div_def,Rat.one_mul] using Rat.mul_pos hv inv
  · apply Rat.le_of_mul_le_mul_right _ ht
    apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt ht),
        Rat.mul_assoc (ν / (2:Rat)^500), Rat.mul_comm (LoadScale.T P A k:Rat) ((2:Rat)^500),
        ← Rat.mul_assoc (ν / (2:Rat)^500),Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    exact Rat.mul_le_mul_of_nonneg_left big (Rat.le_of_lt hv)

variable {ι V : Type} {d : Problem ι} {m : Nat} (b : Body d V m) (F : Frame M)
  (T k : Nat) (ν : Rat)

structure Data : Prop where
  positive : 0 < ν
  third : ∀ a : Masks.Mask m, RouteValid M (hinges a) (traversal M (hinges a)) →
    F.Locked (hinges a) → Reach (ThirdRoot.graph F (hinges a)) 3 2 →
    Top M (hinges a) ν (ν/(T:Rat)) ((k:Rat)*(ν/(T:Rat)))
  left : ∀ a : Masks.Mask m, RouteValid M (hinges a) (traversal M (hinges a)) →
    F.Locked (hinges a) → F.index.kept (hinges a) 2 3 →
    T+k < mass b.all b.w (b.side a) →
    Side M (hinges a) ν (ν/(T:Rat)) (T+k) (mass b.all b.w (b.side a))
  right : ∀ a : Masks.Mask m, RouteValid M (hinges a) (traversal M (hinges a)) →
    F.Locked (hinges a) → F.index.kept (hinges a) 2 3 →
    2*T+k < mass b.all b.w (fun v => Reach (b.edges a) v b.right) →
    Side M (hinges a) ν (ν/(T:Rat)) (2*T+k) (mass b.all b.w (fun v => Reach (b.edges a) v b.right))

variable {b F k ν}

theorem tests {P A : Nat} (mesh : MeshValid M)
    (data : Data b F (LoadScale.T P A k) k ν) :
    RootTests b F (LoadScale.T P A k) k := by
  obtain ⟨pos,bound⟩ := unit_bound P A k ν data.positive
  constructor
  · intro a route lock off
    have owns := (ThirdRoot.ownsThree lock off).1
    exact first mesh route pos (LoadScale.deviation P A k ν (Rat.le_of_lt data.positive))
      bound (data.third a route lock owns)
  · rintro a route lock on (high|high)
    · exact side mesh route pos high (data.left a route lock on high)
    · exact side mesh route pos high (data.right a route lock on high)

end Bridge.RootBudget
