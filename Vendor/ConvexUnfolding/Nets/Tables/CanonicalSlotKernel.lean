module

public import ConvexUnfolding.Nets.Tables.FieldCertificate
public import ConvexUnfolding.Nets.Canonical.TriangleBinding

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Local rational checker for canonical field slots

Slots are constant, four linear terms, and four squares in the inherited box
coordinates. Every check uses just two face triangles and two witness triples.
This file does not claim that an unvalidated witness table is the actual field.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

def canonicalPoint (q k : Nat) : Q2 := (CanB.triL q).getD k (0,0)

def canonicalGradient (H : Nat → Rat) (q : Nat) : Q2 :=
  gradient (canonicalPoint q)
    (fun k => H (corner (lk 64 CF (0,0,0) q) k)) (0,1,2)

def canonicalCapSlot (s q : Nat) (p : Q2) : Q2 :=
  if s=0 then strain (canonicalGradient (baseConstant 0) q) p
  else if s≤4 then
    let g0 := canonicalGradient (baseConstant 0) q
    let g1 := canonicalGradient (baseSlope 0 (s-1)) q
    scale2 (1/2) (add2 (scale2 (dot2 g0 p) g1) (scale2 (dot2 g1 p) g0))
  else strain (canonicalGradient (baseSlope 0 (s-5)) q) p

def canonicalSlotValue (s q : Nat) (ff : Rat × Q2) (p : Q2) : Q2 :=
  add2 (canonicalCapSlot s q p) (add2 ff.2 (scale2 ff.1 (J2 p)))

def canonicalSlotNext (s f g ka kb : Nat) (ff : Rat × Q2) : Rat × Q2 :=
  newField (canonicalSlotValue s f ff) (canonicalCapSlot s)
    (fun k => if k=0 then canonicalPoint f ka else canonicalPoint f kb) (g,0,1)

def canonicalSlotCheck (s f g fa fb ga gb : Nat) (ff fg : Rat × Q2) : Bool :=
  decide (canonicalPoint f fa=canonicalPoint g ga) &&
  decide (canonicalPoint f fb=canonicalPoint g gb) &&
  decide (canonicalSlotNext s f g fa fb ff=fg) &&
  decide (canonicalSlotNext s g f ga gb fg=ff)

theorem canonicalSlotCheck_sound (s f g fa fb ga gb : Nat) (ff fg : Rat × Q2)
    (h : canonicalSlotCheck s f g fa fb ga gb ff fg=true) :
    canonicalPoint f fa=canonicalPoint g ga ∧
    canonicalPoint f fb=canonicalPoint g gb ∧
    canonicalSlotNext s f g fa fb ff=fg ∧
    canonicalSlotNext s g f ga gb fg=ff := by
  simpa only [canonicalSlotCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.canonicalSlotCheck_sound
