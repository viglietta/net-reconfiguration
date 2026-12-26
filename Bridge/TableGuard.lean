import Bridge.GuardScale
import Bridge.Calibration

namespace Bridge.Disk

open ConvexUnfolding MaskAdapter MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.H1Cert ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionH.FixedSupport.Cert (glob vtab)
open ConvexUnfolding.SectionC.FixedGuardData (guardVertex)
open ConvexUnfolding.SectionC.DyadicBounds

noncomputable section

structure Table (N T : Nat) where
  j : Nat
  hj : j < 13
  slots : Nat → Rat
  target : 1 ≤ T
  fourth : slots 3 = 1/(T:Rat)
  H : Nat → Rat
  record : ∀ w, w < 71 → ∃ (v : VRec) (d : Rat),
    vtab[guardVertex (guardSpec j) w]? = some v ∧ DOk glob v d ∧
    H w = (v.pt glob (slots 3) (slots 0) (slots 1) (slots 2) (ReliefSelection.reliefEpsilon N T) d).z

variable {N T : Nat} {M : Mesh}

def Table.model (t : Table N T) : Model where
  j := t.j
  p w := fpPt (guardVertex (guardSpec t.j) w)
  H := t.H
  r := (h1GuardSign t.j : Rat) * h1GuardRho t.j t.slots
  shape := profile_of_vtab t.j N T t.slots _ t.H t.hj t.target t.fourth (fun _ _ => rfl) t.record

def digits (n : Nat) := max sideBits (n+n+2036)

theorem Table.reserve (t : Table N T) {n d : Nat} (big : (T:Rat) ≤ power n)
    (enough : digits n ≤ d) :
    radius d ≤ SectionJ.TheoremT.sideGap ruler ∧ radius d ≤ t.model.r*t.model.r / power 436 :=
  ⟨enough_side (Nat.le_trans (Nat.le_max_left ..) enough),
   enough_row t.j n d t.slots T t.fourth t.target big (Nat.le_trans (Nat.le_max_right ..) enough)⟩

def TableData (F : Frame M) (T n : Nat) : Prop :=
  (T:Rat) ≤ power n ∧
  ∀ b ∈ F.guards, ∃ (c : Obstruction.Copy M b) (t : Table F.N T),
    (∀ i ∈ b.faces, i < M.faces.length) ∧
    ∀ h, MeshValid M → RouteValid M h (traversal M h) → b.Joined M h →
      ∃ (k : Corners M h) (ord : Nat → Order),
        LinearData t.model c h (ordered c ord k.L) (orderedV c ord k.U) ∧ digits n ≤ k.d

theorem table_rejection {F : Frame M} {n : Nat} (data : TableData F T n) :
    Obstruction.Rejects F := by
  apply of_corners
  intro b hb
  obtain ⟨c,t,bounds,make⟩ := data.2 b hb
  refine ⟨c,t.model,bounds,?_⟩
  intro h mesh route conn
  obtain ⟨k,ord,test,hd⟩ := make h mesh route conn
  obtain ⟨side,gap⟩ := t.reserve data.1 hd
  exact ⟨k,ord,test,⟨ruler,side⟩,gap⟩

end
end Bridge.Disk
