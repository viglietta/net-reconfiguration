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

theorem h1_edge_caps_48 :
    ((edgeTags.drop 768).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_49 :
    ((edgeTags.drop 784).take 16).all h1EdgePass = true := by decide +kernel

theorem h1_edge_caps_50 :
    ((edgeTags.drop 800).take 13).all h1EdgePass = true := by decide +kernel

end ConvexUnfolding.SectionJ.Registered
