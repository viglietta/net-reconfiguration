module

public import ConvexUnfolding.Nets.Canonical.DecodeFastData

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Decode certificates through tree lookups

The decode certificates (`DecodeDataA`, `DecodeDataG0`, `DecodeDataG1`) look up blocks of 64 with
`ExteriorMesh.lk 64`, which walks the block lists. The twins below read the same entries from
balanced trees: `E0`, `I0`, `cfF` (literal trees) for the exterior edges, incidences and faces,
and `FastTable.lk2 d (FastTable.ofChunks c)` for the certificate blocks, whose trees the kernel
builds once per declaration. `selFastT_eq`, `inGuardT_eq`, `inBaselineT_eq`, `certAllT_eq` prove the
twins equal to `selFast`, `inGuardF`, `inBaselineF`, `certAll`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

theorem lk64_tree {α : Type} (c : List (List α)) (d : α) :
    lk 64 c d = FastTable.lk2 d (FastTable.ofChunks c) := by
  funext i
  rw [FastTable.lk2_ofChunks]
  rfl

def selFastT (V : Nat → Bool) : List (Nat × Nat) :=
  (List.range 2697).filterMap (fun x =>
    if e0Mask.testBit x && !isPortB (E0 x) && V (I0 x).1 && V (I0 x).2
    then some (I0 x) else none)

theorem selFastT_eq : selFastT = selFast := by
  funext V
  unfold selFastT selFast
  simp only [lkE, lkI]

def inGuardT (g : SectionC.FixedGuardData.GuardSpec) (q : Nat) : Bool :=
  let t := cfF q
  decide (q<1797) && guardVerts g t.1 && guardVerts g t.2.1 && guardVerts g t.2.2

theorem inGuardT_eq : inGuardT = inGuardF := by
  funext g q
  unfold inGuardT inGuardF
  rw [cfF_eq]

def inBaselineT (b : Nat × Nat) (q : Nat) : Bool :=
  let t := cfF q
  decide (q<561) && (t.1==b.2 || t.2.1==b.2 || t.2.2==b.2)

theorem inBaselineT_eq : inBaselineT = inBaselineF := by
  funext b q
  unfold inBaselineT inBaselineF
  rw [cfF_eq]

def certAllT (V : Nat → Bool) (Ec : List (List (Nat × Nat))) (Lc Pc Ic Dc : List (List Nat))
    (m k : Nat) : Bool :=
  let L := FastTable.lk2 0 (FastTable.ofChunks Lc)
  shapeOK Ec && shapeOK Lc && Lc.flatten.length==1797 && Ec.flatten.length==m &&
  Ec.flatten.all (fun e => decide (e.1<1797) && decide (e.2<1797) && L e.1==L e.2) &&
  (List.range 1797).all (certQ L (FastTable.lk2 0 (FastTable.ofChunks Pc))
    (FastTable.lk2 0 (FastTable.ofChunks Ic)) (FastTable.lk2 0 (FastTable.ofChunks Dc))
    (FastTable.lk2 (0,0) (FastTable.ofChunks Ec)) m) &&
  m+((List.range 1797).filter (fun q => V q && L q==q)).length==(List.range 1797).countP V &&
  ((List.range 1797).filter (fun q => V q && L q==q)).length==k

theorem certAllT_eq : certAllT = certAll := by
  funext V Ec Lc Pc Ic Dc m k
  unfold certAllT certAll
  simp only [lk64_tree]

end ConvexUnfolding.SectionI.CanB
