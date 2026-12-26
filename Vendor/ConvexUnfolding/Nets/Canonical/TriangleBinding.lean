module

public import ConvexUnfolding.Nets.Canonical.Reflections0
public import ConvexUnfolding.Nets.Canonical.Reflections1
public import ConvexUnfolding.Nets.Canonical.Reflections2
public import ConvexUnfolding.Nets.Canonical.Triangles0
public import ConvexUnfolding.Nets.Canonical.Triangles1
public import ConvexUnfolding.Nets.Canonical.Triangles2
public import ConvexUnfolding.Nets.Canonical.Triangles3

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The actual canonical layout has exactly the recorded triangles

Generated; exact bounded kernel checks.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Ext

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

theorem reflections_all : (List.range 660).all reflectionCheck = true := by
  rw [← reflectionBlock_eq, List.all_flatten]
  simp only [reflectionBlockC, List.all_cons, List.all_nil, reflections_check0, reflections_check1, reflections_check2, reflections_check3, reflections_check4, reflections_check5, reflections_check6, reflections_check7, reflections_check8, reflections_check9, reflections_check10, reflections_check11, reflections_check12, reflections_check13, reflections_check14, reflections_check15, reflections_check16, reflections_check17, reflections_check18, reflections_check19, reflections_check20, reflections_check21, reflections_check22, reflections_check23, reflections_check24, reflections_check25, reflections_check26, reflections_check27, reflections_check28, reflections_check29, reflections_check30, reflections_check31, reflections_check32, reflections_check33, reflections_check34, reflections_check35, reflections_check36, reflections_check37, reflections_check38, reflections_check39, reflections_check40, reflections_check41, reflections_check42, reflections_check43, reflections_check44, reflections_check45, reflections_check46, reflections_check47, reflections_check48, reflections_check49, reflections_check50, reflections_check51, reflections_check52, reflections_check53, reflections_check54, reflections_check55, reflections_check56, reflections_check57, reflections_check58, reflections_check59, reflections_check60, reflections_check61, reflections_check62, reflections_check63, reflections_check64, reflections_check65, reflections_check66, reflections_check67, reflections_check68, reflections_check69, reflections_check70, reflections_check71, reflections_check72, reflections_check73, reflections_check74, reflections_check75, reflections_check76, reflections_check77, reflections_check78, reflections_check79, reflections_check80, reflections_check81, reflections_check82, Bool.and_true]

theorem triangles_all : (List.range 1797).all faceCodeCheck = true := by
  rw [← triangleBlock_eq, List.all_flatten]
  simp only [triangleBlockC, List.all_cons, List.all_nil, triangles_check0, triangles_check1, triangles_check2, triangles_check3, triangles_check4, triangles_check5, triangles_check6, triangles_check7, triangles_check8, triangles_check9, triangles_check10, triangles_check11, triangles_check12, triangles_check13, triangles_check14, triangles_check15, triangles_check16, triangles_check17, triangles_check18, triangles_check19, triangles_check20, triangles_check21, triangles_check22, triangles_check23, triangles_check24, triangles_check25, triangles_check26, triangles_check27, triangles_check28, triangles_check29, triangles_check30, triangles_check31, triangles_check32, triangles_check33, triangles_check34, triangles_check35, triangles_check36, triangles_check37, triangles_check38, triangles_check39, triangles_check40, triangles_check41, triangles_check42, triangles_check43, triangles_check44, triangles_check45, triangles_check46, triangles_check47, triangles_check48, triangles_check49, triangles_check50, triangles_check51, triangles_check52, triangles_check53, triangles_check54, triangles_check55, triangles_check56, triangles_check57, triangles_check58, triangles_check59, triangles_check60, triangles_check61, triangles_check62, triangles_check63, triangles_check64, triangles_check65, triangles_check66, triangles_check67, triangles_check68, triangles_check69, triangles_check70, triangles_check71, triangles_check72, triangles_check73, triangles_check74, triangles_check75, triangles_check76, triangles_check77, triangles_check78, triangles_check79, triangles_check80, triangles_check81, triangles_check82, triangles_check83, triangles_check84, triangles_check85, triangles_check86, triangles_check87, triangles_check88, triangles_check89, triangles_check90, triangles_check91, triangles_check92, triangles_check93, triangles_check94, triangles_check95, triangles_check96, triangles_check97, triangles_check98, triangles_check99, triangles_check100, triangles_check101, triangles_check102, triangles_check103, triangles_check104, triangles_check105, triangles_check106, triangles_check107, triangles_check108, triangles_check109, triangles_check110, triangles_check111, triangles_check112, triangles_check113, triangles_check114, triangles_check115, triangles_check116, triangles_check117, triangles_check118, triangles_check119, triangles_check120, triangles_check121, triangles_check122, triangles_check123, triangles_check124, triangles_check125, triangles_check126, triangles_check127, triangles_check128, triangles_check129, triangles_check130, triangles_check131, triangles_check132, triangles_check133, triangles_check134, triangles_check135, triangles_check136, triangles_check137, triangles_check138, triangles_check139, triangles_check140, triangles_check141, triangles_check142, triangles_check143, triangles_check144, triangles_check145, triangles_check146, triangles_check147, triangles_check148, triangles_check149, triangles_check150, triangles_check151, triangles_check152, triangles_check153, triangles_check154, triangles_check155, triangles_check156, triangles_check157, triangles_check158, triangles_check159, triangles_check160, triangles_check161, triangles_check162, triangles_check163, triangles_check164, triangles_check165, triangles_check166, triangles_check167, triangles_check168, triangles_check169, triangles_check170, triangles_check171, triangles_check172, triangles_check173, triangles_check174, triangles_check175, triangles_check176, triangles_check177, triangles_check178, triangles_check179, triangles_check180, triangles_check181, triangles_check182, triangles_check183, triangles_check184, triangles_check185, triangles_check186, triangles_check187, triangles_check188, triangles_check189, triangles_check190, triangles_check191, triangles_check192, triangles_check193, triangles_check194, triangles_check195, triangles_check196, triangles_check197, triangles_check198, triangles_check199, triangles_check200, triangles_check201, triangles_check202, triangles_check203, triangles_check204, triangles_check205, triangles_check206, triangles_check207, triangles_check208, triangles_check209, triangles_check210, triangles_check211, triangles_check212, triangles_check213, triangles_check214, triangles_check215, triangles_check216, triangles_check217, triangles_check218, triangles_check219, triangles_check220, triangles_check221, triangles_check222, triangles_check223, triangles_check224, Bool.and_true]

/-- The previously open exact triangle-coordinate check. -/
theorem triangles_ok : TriOK := by
  apply List.all_eq_true.mpr
  intro q hq
  exact triCheck_of_code_checks
    (fun k hk => List.all_eq_true.mp reflections_all k (List.mem_range.mpr hk))
    q (List.mem_range.mp hq) (List.all_eq_true.mp triangles_all q hq)

/-- EXT's actual canonical footprint triangles equal the recorded table. -/
theorem actual_triangles : triOf footP 1 e0 = triL :=
  triOf_e0 verts_ok triangles_ok

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.triangles_ok
#print axioms ConvexUnfolding.SectionJ.Canonical.actual_triangles
