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

theorem h1_edge_caps_24 :
    ((edgeTags.drop 384).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_25 :
    ((edgeTags.drop 400).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_26 :
    ((edgeTags.drop 416).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_27 :
    ((edgeTags.drop 432).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_28 :
    ((edgeTags.drop 448).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_29 :
    ((edgeTags.drop 464).take 16).all h1EdgePass = true := by decide +kernel

end ConvexUnfolding.SectionJ.Registered
