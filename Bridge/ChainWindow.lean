import Bridge.ChainExteriorScore

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Fib.Hol SectionI.Fib.CT
open SectionI.Fib.CP SectionC.DyadicBounds
open SingleCut RootCut RootSources

noncomputable section
set_option maxHeartbeats 600000
variable {ι : Type} {d : Problem ι} {m : Nat} {D : BinaryTarget.Data} {M : Mesh}
    {p q L : Nat} {mask : List Bool} {H : Nat → Rat}
    {X Lay : Nat → Triangle Rat} {V : Nat → Fin 3 → Point Rat} {s B : Rat}
    {j c f : Nat}

structure Window (d : Problem ι) (D : BinaryTarget.Data) (M : Mesh) (mask : List Bool)
    (p q j f c : Nat) (H : Nat → Rat) (Lay : Nat → Triangle Rat)
    (V : Nat → Fin 3 → Point Rat) where
  y : Nat
  candidate : y ∈ G4.candidates c
  external : Nat → List Nat
  fallback : Nat → Nat → Nat
  outer : List Nat
  rim : let t := table d H V external fallback
    Rim d (Holonomy.pos (points d p q H)) (vel D M mask t) (lf d D M mask t)
      (ns d p q t) outer c (fixed d y)
  cut : let t := table d H V external fallback
    let ℓ := lf d D M mask t
    let P := Holonomy.pos (points d p q H)
    ℓ c (fixed d y) ≠ ℓ (fixed d y) c ∧
      ∃ u v, CutSide D M mask Lay P (ℓ c (fixed d y)) c (fixed d y) 150 u ∧
        CutSide D M mask Lay P (ℓ (fixed d y) c) (fixed d y) c 150 v
  charges : let t := table d H V external fallback
    Charges d j c outer (sample d D M mask p q t [] c (fixed d y)).κ
  cap : let t := table d H V external fallback
    lsum outer (sample d D M mask p q t [] c (fixed d y)).κ ≤ 23*power f

variable (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (route : RouteValid M mask (traversal M mask)) (fine : Precision d p q L)
    (locked : (frameOf reg).Locked mask)
    (frame : InFrame d D M mask p q H X Lay V s B)
    (rows : Padded.Labels d m) (test : Masks.Mask m → Bool)
    (small : s ≤ 1) (gap : 2*CornerBounds.loss s B < unit d/64)
    (prec : CornerBounds.loss s B < radius (fractionBits (Padded.count d) f + 150))
    (hj : 1 ≤ j) (split : Padded.T d = (64*Padded.h d+1)*j)

include reg route fine locked frame rows test small gap prec hj split

theorem Window.estimate (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (w : Window d D M mask p q j f c H Lay V) :
    let t := table d H V w.external w.fallback
    let S := w.outer ++ branch reg rows test mask c
    let g := sample d D M mask p q t S c (fixed d w.y)
    AtCut M mask (unit d) g ∧ G4.mu c < dist g ∧ g.proj 3 = dist g ∧
      g.part w.outer ≤ ((allowance d c:Rat)*unit d + unit d/64)*dist g := by
  intro t S g
  have hit := at_cut (external:=w.external) (fallback:=w.fallback) (outer:=w.outer)
    reg route fine locked frame rows test hc w.candidate small gap prec w.rim w.cut w.cap
  obtain ⟨gt,e,_⟩ := projection d p q D M mask t H S hc w.candidate
  exact ⟨hit,gt,e,outside_part hj split hc w.candidate w.outer w.rim.simple g rfl rfl
    (fixed_projection d p q t H) w.charges⟩

theorem Window.third (yes : Reach (forest reg mask) 3 2)
    (w : Window d D M mask p q j f 2 H Lay V) :
    ChainRoots.Top (mesh:=M) d p q mask := by
  obtain ⟨hit,_,e,h⟩ :=
    Window.estimate reg route fine locked frame rows test small gap prec hj split (.inr (.inr rfl)) w
  apply with_third reg route fine rows test (frame.strain w.external w.fallback)
    H w.candidate w.outer yes rfl hit
  have a : allowance d 2 = Padded.h d := by simp [allowance,ReliefSelection.baselineLoad]
  rw [a,← e] at h
  exact h

theorem Window.side_result (hc : c = 0 ∨ c = 1)
    (w : Window d D M mask p q j f c H Lay V)
    (edges : Sequence.Matches d rows (frameOf reg))
    (owns : Padded.Point d → Prop)
    (list : branch reg rows test mask c =
      owned (Sequence.numbering d rows (frameOf reg) test (Sequence.frame_size d _ rfl) edges) owns) :
    ChainRoots.Side d rows test
      (Sequence.numbering d rows (frameOf reg) test (Sequence.frame_size d _ rfl) edges)
      p q mask (allowance d c) c owns := by
  obtain ⟨hit,gt,_,h⟩ :=
    Window.estimate reg route fine locked frame rows test small gap prec hj split (by omega) w
  rw [show G4.mu c = 1/32 by unfold G4.mu; split; omega; rfl] at gt
  exact side reg route fine (frame.strain w.external w.fallback) _ rows test
    (Sequence.frame_size d _ rfl) edges hit (by rw [list]) (Rat.le_of_lt gt) h

end
end Bridge.Chain.Cuts
