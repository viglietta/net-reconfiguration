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

theorem h1_edge_caps_12 :
    ((edgeTags.drop 192).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_13 :
    ((edgeTags.drop 208).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_14 :
    ((edgeTags.drop 224).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_15 :
    ((edgeTags.drop 240).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_16 :
    ((edgeTags.drop 256).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_17 :
    ((edgeTags.drop 272).take 16).all h1EdgePass = true := by decide +kernel

end ConvexUnfolding.SectionJ.Registered
