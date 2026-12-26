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

theorem h1_edge_caps_18 :
    ((edgeTags.drop 288).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_19 :
    ((edgeTags.drop 304).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_20 :
    ((edgeTags.drop 320).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_21 :
    ((edgeTags.drop 336).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_22 :
    ((edgeTags.drop 352).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_23 :
    ((edgeTags.drop 368).take 16).all h1EdgePass = true := by decide +kernel

end ConvexUnfolding.SectionJ.Registered
