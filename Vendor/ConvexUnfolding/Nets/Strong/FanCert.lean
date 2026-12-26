module

public import ConvexUnfolding.Nets.Strong.StrictCert

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Fan pairs in certificate form (the certificate route around Lemma F)

Module `ConvexUnfolding.Nets.Strong.FanCert`,
namespace `ConvexUnfolding.SectionI.Strong.FanCert`.

The fan pairs of `StrongForwardSpec` (two faces of one wedge, glued only at the apex `o`) are
safe by Lemma F (face-angle sum `< 2π`). The certificate route replaces Lemma F, pair by pair,
by a line through the apex: the first face weakly on one side, the two non-apex corners of the
second face strictly on the other side. Such a line is a `StrictCert.GlueCert` whose only zero
comparison on the second face is the apex, which is the glued corner. The sign conditions are
four orientation determinants of developed coordinates, the same kind of comparison that the
weak proof's Theorem T / Corollary T transfers when the reference sign is strict.

Proved:

* `side_self`: the apex lies on every line through it;
* **`glueCert_apex`**: corner `ks` of `s` and corner `kt` of `t` are the apex `o`, the mask marks
  `ks`, every corner of `s` has `side ≤ 0`, and every other corner of `t` has `side > 0` ⇒
  `GlueCert E o s t g`;
* **`glueCert_fan`**: the developed fan form `s = (o, a, b)`, `t = (o, c, d)` with the line
  direction `E` (for instance a ray `A_l − o` of the fan): `side E o a ≤ 0`, `side E o b ≤ 0`,
  `0 < side E o c`, `0 < side E o d`, `g 0 = true` ⇒ `GlueCert E o s t g`, hence (by
  `contactGlued_of_cert`) closed contact only at the apex;
* `contactGlued_fan`: the closed-contact conclusion directly.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Strong.FanCert

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI.PropW (side)
open ConvexUnfolding.SectionI.Strong.ClosedContact
open ConvexUnfolding.SectionI.Strong.StrictCert (GlueCert contactGlued_of_cert)

theorem side_self (E o : Point Rat) : side E o o=0 := by
  show E.1*(o.2-o.2)-E.2*(o.1-o.1)=0
  grind

/-- **A line through the apex certifies a pair glued at the apex.** -/
theorem glueCert_apex (E o : Point Rat) (s t : Triangle Rat) (g : Fin 3 → Bool) (ks kt : Fin 3)
    (hso : corner s ks=o) (hto : corner t kt=o) (hg : g ks=true)
    (hs : ∀ k, side E o (corner s k)≤0) (ht : ∀ k, k≠kt → 0<side E o (corner t k)) :
    GlueCert E o s t g := by
  refine ⟨hs, fun k => ?_, fun k hk => ?_⟩
  · by_cases hkt : k=kt
    · rw [hkt, hto, side_self]; exact Rat.le_refl
    · exact Rat.le_of_lt (ht k hkt)
  · by_cases hkt : k=kt
    · exact ⟨ks, hg, by rw [hso, hkt, hto]⟩
    · have := ht k hkt
      rw [hk] at this
      exact absurd this (Rat.lt_irrefl)

/-- **Developed fan pair** `(o, a, b)`, `(o, c, d)` glued at the apex `o`. -/
theorem glueCert_fan (E o a b c d : Point Rat) (g : Fin 3 → Bool) (hg : g 0=true)
    (hsa : side E o a≤0) (hsb : side E o b≤0) (htc : 0<side E o c) (htd : 0<side E o d) :
    GlueCert E o ⟨o, a, b⟩ ⟨o, c, d⟩ g := by
  refine glueCert_apex E o _ _ g 0 0 rfl rfl hg (fun k => ?_) (fun k hk => ?_)
  · rcases MaskPermutation.fin3_cases k with rfl | rfl | rfl
    · show side E o o≤0; rw [side_self]; exact Rat.le_refl
    · exact hsa
    · exact hsb
  · rcases MaskPermutation.fin3_cases k with rfl | rfl | rfl
    · exact absurd rfl hk
    · exact htc
    · exact htd

theorem contactGlued_fan (E o a b c d : Point Rat) (g : Fin 3 → Bool) (hg : g 0=true)
    (hsa : side E o a≤0) (hsb : side E o b≤0) (htc : 0<side E o c) (htd : 0<side E o d) :
    ContactGlued (⟨o, a, b⟩ : Triangle Rat) ⟨o, c, d⟩ g :=
  contactGlued_of_cert E o _ _ g (glueCert_fan E o a b c d g hg hsa hsb htc htd)

end ConvexUnfolding.SectionI.Strong.FanCert
