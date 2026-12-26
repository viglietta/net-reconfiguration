import Bridge.ChainRotationCap

namespace Bridge.Chain.Cuts.FanPath
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity RationalArea
open SectionI SectionI.PropW SectionI.Fib.CT SectionI.Fib.Hol
open SectionC.DyadicBounds
open GuardErrors SingleCut

noncomputable section
set_option maxHeartbeats 800000
variable {n H C A k p q L c y x f : Nat} {D : BinaryTarget.Data} {M : Mesh}
    {mask : List Bool} {V : Nat → Fin 3 → Point Rat}
    {X Lay : Nat → Triangle Rat} {s B : Rat} {Q : Nat → Q3} {l : List Nat}

def capBits (N : Nat) (M : Mesh) (C A : Nat) := 2*(901+N)+8*C+frameBits M C A+8

variable (I : Instance n) (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (route : RouteValid M mask (traversal M mask))
    (fine : Precision I.problem p q L)
    (close : Close D (GuardReady.chart I p q H) Q C A k)
    (frame : InFrame I.problem D M mask p q (fixedHeights (Padded.count I.problem) H I)
      X Lay V s B) (bound : B ≤ 5*power (frameBits M C A))

include reg route fine close frame bound

theorem star_cap (hc : c < 3) (hx : node c x) :
    let d := I.problem
    let t := fan reg mask (fixedHeights (Padded.count d) H I) V
    let g := sample d D M mask p q t [] c (fixed d y)
    g.κ (fixed d x) ≤ power (size d+(8*C+frameBits M C A+8)) := by
  intro d t g
  let u := vel D M mask t
  let P := Holonomy.pos (GuardReady.chart I p q H)
  let ℓ := lf d D M mask t
  let nb := ns d p q t
  change kap P u ℓ (fixed d x) (nb (fixed d x)) ≤ _
  apply sum_bound _ _ (spokes reg fine hc hx)
  intro w hw
  obtain ⟨i,j,a,b⟩ := limits reg route fine hc hx hw
  have low := rotation_at I reg fine close frame bound i j a
  have high := rotation_at I reg fine close frame bound i j b
  let l := rotOf P u (ℓ (fixed d x) w) (fixed d x) w
  let r := rotOf P u (ℓ w (fixed d x)) (fixed d x) w
  let m := 8*C+frameBits M C A+7
  change l.abs ≤ power m at low
  change r.abs ≤ power m at high
  change l-r ≤ power (m+1)
  rw [power_add,show power 1 = 2 by decide +kernel]
  have := le_abs l
  have := neg_abs_le r
  grind only

theorem cap (hc : c < 3) (b : Boundary c y l)
    (digits : capBits (Padded.count I.problem) M C A ≤ f) :
    let d := I.problem
    let t := fan reg mask (fixedHeights (Padded.count d) H I) V
    let g := sample d D M mask p q t [] c (fixed d y)
    lsum (l.map (fixed d)) g.κ ≤ 23*power f := by
  intro d t g
  have length : (l.map (fixed d)).length ≤ size d := by
    rw [List.length_map]
    refine count_le b.simple (fun i hi => ?_)
    have h := b.supported i hi
    unfold node at h
    unfold size
    omega
  have h := sum_bound _ g.κ length (b:=size d+(8*C+frameBits M C A+8)) (by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact star_cap I reg route fine close frame bound hc (b.supported i hi))
  have le : size d+(size d+(8*C+frameBits M C A+8)) ≤ f := by
    unfold capBits at digits
    unfold size d
    omega
  have := power_mono _ _ le
  have := power_nonneg f
  grind only

end
end Bridge.Chain.Cuts.FanPath
