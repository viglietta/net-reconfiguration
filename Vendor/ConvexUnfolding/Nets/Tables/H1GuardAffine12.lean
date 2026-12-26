module
public import ConvexUnfolding.Nets.Tables.H1TemplateData

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.
# Actual guard affine table certificates
Only fixed vertices and integer equalities are checked. No mask or field enumeration.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
theorem h1GuardAffine_12 :
    (List.range 71).all (h1GuardAffineCheck 12)=true := by decide +kernel
theorem h1GuardOrientation_12 : h1GuardOrientationCheck 12=true := by decide +kernel
end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1GuardAffine_12
