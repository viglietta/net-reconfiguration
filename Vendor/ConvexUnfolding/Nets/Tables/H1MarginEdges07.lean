module

public import ConvexUnfolding.Nets.Tables.H1MarginScores

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Bounded integer checks over the literal H1 edge tags. Each theorem evaluates at most 16 tags.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI.H1Cert (edgeTags)
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem h1_edge_caps_42 :
    ((edgeTags.drop 672).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_43 :
    ((edgeTags.drop 688).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_44 :
    ((edgeTags.drop 704).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_45 :
    ((edgeTags.drop 720).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_46 :
    ((edgeTags.drop 736).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_47 :
    ((edgeTags.drop 752).take 16).all h1EdgePass = true := by decide +kernel

end ConvexUnfolding.SectionJ.Registered
