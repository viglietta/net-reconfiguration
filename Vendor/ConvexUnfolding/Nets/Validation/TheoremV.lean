module

public import ConvexUnfolding.Nets.Validation.Transfer
public import ConvexUnfolding.Nets.Validation.EdgeCount
public import ConvexUnfolding.Nets.Body.Spec

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Theorem V: reduction of `Interface.TheoremVSpec (Con.bodyData H)` to reference obligations

Module `ConvexUnfolding.Nets.Validation.TheoremV`.

**What is proved.**
* `ratCode_value`, `points_data`, `faceLabels_data`: the CUN record `b.data` of a physical body
  decodes (via `VertexCode.point`, `FaceCode.label`) to exactly `b.vertices` and the face labels.
* `theoremVSpec_of_certificates`: for any `bodyData`, canonical records with a `HullCertificate`,
  `InputAreas` and `1798 + 2N` faces satisfy `TheoremVSpec` (`meshFromData` succeeds by Lemma V5,
  `ConvexUnfolding.Nets.Validation.StrictHull`; edge count `2697 + 3N` by `ConvexUnfolding.Nets.Validation.EdgeCount`).
* `theoremV_of_certificates`: the instance for the frozen `Con.bodyData H` (canonicity from
  `PhysicalBody.data_canonical`, face count from `Con.physicalBody_spec`).
* `theoremV_of_reference_gap`: the same from a `GapCertificate` of the *reference* points
  `refList o` with the constructed face labels, a coordinate bound `B`, and the inequality
  `336·e·B² < s·δ` (`e = 2^A s⁴`); nearness of physical and reference points is taken from
  `Con.physical_near_reference` (i.e. from `checkBody_sound`), not assumed.

In particular `Val.theoremV` is **not** proved yet.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Val

open ConvexUnfolding.RationalArea ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionI.Interface (W)

/-! ## 1. The CUN record of a physical body decodes to its points and labels -/

theorem ratCode_value (q : Rat) : (Interface.ratCode q).value=q := by
  unfold Interface.ratCode RationalCode.value
  have hd : q.den-1+1=q.den := Nat.sub_add_cancel (Nat.pos_of_ne_zero q.den_nz)
  simp only [hd]
  have hn : (if decide (q.num<0)=true then -(Int.ofNat q.num.natAbs) else Int.ofNat q.num.natAbs)=
      q.num := by
    by_cases h : q.num<0
    · simp [h]; omega
    · simp [h]; omega
  rw [hn]
  show (q.num : Rat)/((q.den : Int) : Rat)=q
  rw [Rat.intCast_natCast]
  exact (Rat.mkRat_eq_div q.num q.den).symm.trans (Rat.mkRat_self q)

theorem points_data (b : Interface.PhysicalBody) : points b.data=b.vertices := by
  unfold points Interface.PhysicalBody.data
  rw [List.map_map]
  conv => rhs; rw [←List.map_id b.vertices]
  apply List.map_congr_left
  intro p _
  show (⟨(Interface.ratCode p.x).value,(Interface.ratCode p.y).value,(Interface.ratCode p.z).value⟩ : Q3)=p
  rw [ratCode_value,ratCode_value,ratCode_value]

theorem faceLabels_data (b : Interface.PhysicalBody) : faceLabels b.data=b.faces.map Prod.fst := by
  unfold faceLabels Interface.PhysicalBody.data
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  rfl

/-! ## 2. Theorem V from certificates -/

/-- **Theorem V, generic form.** For any body-record function: canonical records whose points
and labels carry a hull certificate, whose areas are exact and positive, and which have
`1798 + 2N` faces satisfy `Interface.TheoremVSpec`. -/
theorem theoremVSpec_of_certificates (bodyData : W → Data)
    (hcan : ∀ x src, BinarySource.parse x=some src → Interface.DataCanonical (bodyData x))
    (hcert : ∀ x src, BinarySource.parse x=some src →
      HullCertificate (points (bodyData x)) (faceLabels (bodyData x)))
    (harea : ∀ x src, BinarySource.parse x=some src → MeshValidationComplete.InputAreas (bodyData x))
    (hfaces : ∀ x src, BinarySource.parse x=some src →
      (bodyData x).faces.length=1798+2*Interface.srcN x) :
    Interface.TheoremVSpec bodyData := by
  intro x src hx
  obtain ⟨m,hm⟩ := meshFromData_of_certificate _ (hcert x src hx) (harea x src hx)
  refine ⟨hcan x src hx,by rw [hm]; rfl,?_⟩
  have hmesh : Interface.meshOf (bodyData x)=m := by unfold Interface.meshOf; rw [hm]; rfl
  rw [hmesh]
  have := meshFromData_edge_count _ m hm
  rw [hfaces x src hx] at this
  unfold Interface.Kext
  omega

/-- **Theorem V for the frozen constructor, from a certificate of the physical body.** -/
theorem theoremV_of_certificates (H : W → Nat)
    (hcert : ∀ x src, BinarySource.parse x=some src →
      HullCertificate (Con.physicalBody H x).vertices ((Con.physicalBody H x).faces.map Prod.fst))
    (harea : ∀ x src, BinarySource.parse x=some src →
      MeshValidationComplete.InputAreas (Con.bodyData H x)) :
    Interface.TheoremVSpec (Con.bodyData H) := by
  apply theoremVSpec_of_certificates
  · intro x _ _; exact Interface.PhysicalBody.data_canonical _
  · intro x src hx; unfold Con.bodyData; rw [points_data,faceLabels_data]; exact hcert x src hx
  · exact harea
  · intro x src hx
    obtain ⟨o,hr,_⟩ := Con.reference_spec H x src hx
    have hsp := Con.physicalBody_spec H x src hx o hr
    unfold Con.bodyData Interface.PhysicalBody.data
    simp only [List.length_map]
    exact hsp.2.2.2.2.2.2.2.1

/-! ## 3. Theorem V from a gap certificate of the reference -/

/-- The reference points `(x_v, y_v, H_v)`, `v < 901 + N`, of a reference output. -/
def refList (o : SectionD.BinarySourceAssembly.Output) : List Q3 :=
  (List.range (Con.vertexCount o)).map (Con.refPoint o)

/-- The scheduled squeeze `s = 2^-k`. -/
def squeezeAt (H : W → Nat) (x : W) : Rat := Con.squeezeOf (Con.schedule H x).k

/-- The per-coordinate error `e = 2^A t²`, `t = s²` (bound of `Con.physical_near_reference`). -/
def errAt (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) : Rat :=
  SectionC.DyadicBounds.power o.certificate.error*(squeezeAt H x*squeezeAt H x)*
    (squeezeAt H x*squeezeAt H x)

theorem pointAt_map_range (f : Nat → Q3) (n v : Nat) (hv : v<n) :
    pointAt ((List.range n).map f) v=f v := by
  rw [pointAt_eq_getElem _ _ (by simp only [List.length_map,List.length_range]; omega)]
  simp

theorem squeezeOf_pos (k : Nat) : 0<Con.squeezeOf k :=
  inverse_positive _ (SectionC.DyadicBounds.power_pos k)

theorem squeezeOf_le_one (k : Nat) : Con.squeezeOf k≤1 := by
  have hp := SectionC.DyadicBounds.power_one_le k
  have hs := squeezeOf_pos k
  have e : Con.squeezeOf k*SectionC.DyadicBounds.power k=1 := by
    unfold Con.squeezeOf
    have := SectionC.DyadicBounds.power_ne_zero k
    grind
  have m := Rat.mul_nonneg (show 0≤Con.squeezeOf k by grind)
    (show 0≤SectionC.DyadicBounds.power k-1 by grind)
  grind

/-- **Theorem V for the frozen constructor, from the reference.** If, on every valid word,
the reference points with the constructed face labels carry a gap certificate with gap `δ`,
the reference scaled to height `s` is bounded by `B ≥ e`, and `336·e·B² < s·δ`
(`e = 2^A s⁴`, the certified per-coordinate error), and the supplied areas are exact, then
`TheoremVSpec (Con.bodyData H)` holds. The nearness of physical and reference points is
`Con.physical_near_reference` (from `checkBody_sound`), not a hypothesis. -/
theorem theoremV_of_reference_gap (H : W → Nat)
    (hgap : ∀ x src o, BinarySource.parse x=some src → Con.reference H x=some o →
      ∃ δ B : Rat, GapCertificate (refList o) ((Con.physicalBody H x).faces.map Prod.fst) δ ∧
        (∀ v, v<Con.vertexCount o → VBounded (scaleZ (squeezeAt H x) (Con.refPoint o v)) B) ∧
        errAt H x o≤B ∧ 336*errAt H x o*B*B<squeezeAt H x*δ)
    (harea : ∀ x src, BinarySource.parse x=some src →
      MeshValidationComplete.InputAreas (Con.bodyData H x)) :
    Interface.TheoremVSpec (Con.bodyData H) := by
  apply theoremV_of_certificates H _ harea
  intro x src hx
  obtain ⟨o,hr,_⟩ := Con.reference_spec H x src hx
  obtain ⟨δ,B,hc,hbox,heB,hg⟩ := hgap x src o hx hr
  have hsp := Con.physicalBody_spec H x src hx o hr
  have hv : (Con.physicalBody H x).vertices=
      (List.range (Con.vertexCount o)).map (Con.physicalPoint o (squeezeAt H x)) := by
    rw [hsp.2.1]; rfl
  rw [hv]
  have hs := squeezeOf_pos (Con.schedule H x).k
  have hs1 := squeezeOf_le_one (Con.schedule H x).k
  have hlenr : (refList o).length=Con.vertexCount o := by
    simp only [refList,List.length_map,List.length_range]
  have hlenp : ((List.range (Con.vertexCount o)).map (Con.physicalPoint o (squeezeAt H x))).length=
      (refList o).length := by rw [List.length_map,hlenr,List.length_range]
  refine hullCertificate_transfer (refList o) _ _ hlenp
    (squeezeAt H x) (errAt H x o) B δ hs ?_ ?_ heB hg hc
  · intro v hvl
    rw [hlenr] at hvl
    rw [pointAt_map_range _ _ _ hvl,refList,pointAt_map_range _ _ _ hvl]
    have hn := Con.physical_near_reference H x src hx o hr v hvl
    dsimp only at hn
    obtain ⟨n1,n2,n3⟩ := hn
    have he0 : 0≤errAt H x o := bounded_nonnegative _ _ n1
    refine ⟨n1,n2,?_⟩
    have h3 := bounded_scale (squeezeAt H x) _ _ (by unfold squeezeAt; grind) n3
    have eq : (sub3 (Con.physicalPoint o (squeezeAt H x) v) (scaleZ (squeezeAt H x) (Con.refPoint o v))).z=
        squeezeAt H x*(SectionC.PointwiseEvaluation.value (squeezeAt H x*squeezeAt H x) (Con.vertexE3 o v).z-
          (Con.refPoint o v).z) := by
      unfold sub3 scaleZ Con.physicalPoint; simp only; grind
    rw [eq]
    apply bounded_mono _ _ _ h3
    have m := Rat.mul_nonneg (show 0≤1-squeezeAt H x by unfold squeezeAt; grind) he0
    show squeezeAt H x*errAt H x o≤errAt H x o
    grind
  · intro v hvl
    rw [hlenr] at hvl
    rw [refList,pointAt_map_range _ _ _ hvl]
    exact hbox v hvl

end ConvexUnfolding.SectionI.Val
