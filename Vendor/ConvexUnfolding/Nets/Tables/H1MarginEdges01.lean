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

theorem h1_edge_caps_06 :
    ((edgeTags.drop 96).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_07 :
    ((edgeTags.drop 112).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_08 :
    ((edgeTags.drop 128).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_09 :
    ((edgeTags.drop 144).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_10 :
    ((edgeTags.drop 160).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_11 :
    ((edgeTags.drop 176).take 16).all h1EdgePass = true := by decide +kernel

end ConvexUnfolding.SectionJ.Registered
