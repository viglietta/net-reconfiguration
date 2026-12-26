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

theorem h1_edge_caps_00 :
    ((edgeTags.drop 0).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_01 :
    ((edgeTags.drop 16).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_02 :
    ((edgeTags.drop 32).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_03 :
    ((edgeTags.drop 48).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_04 :
    ((edgeTags.drop 64).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_05 :
    ((edgeTags.drop 80).take 16).all h1EdgePass = true := by decide +kernel

end ConvexUnfolding.SectionJ.Registered
