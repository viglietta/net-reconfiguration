module
public import ConvexUnfolding.Nets.Canonical.WPureJointCheck0
public import ConvexUnfolding.Nets.Canonical.WPureJointCheck1
public import ConvexUnfolding.Nets.Canonical.WPureJointCheck2
public import ConvexUnfolding.Nets.Canonical.WPureJointCheck3
public import ConvexUnfolding.Nets.Canonical.WPureJointCheck4
public import ConvexUnfolding.Nets.Canonical.WPureJointCheck5
public import ConvexUnfolding.Nets.Canonical.WPureJointCheck6
public import ConvexUnfolding.Nets.Canonical.WPureJointCheck7

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The integer row checks exhaust the full A pure coefficient table.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.PureKeys
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.TriangleSemantics
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

theorem all_joint_chunks (j : Nat) (hj : j<361) : jointChunk j=true := by
  by_cases h : j<48
  · exact block0 j (by omega) h
  by_cases h : j<96
  · exact block1 j (by omega) h
  by_cases h : j<144
  · exact block2 j (by omega) h
  by_cases h : j<192
  · exact block3 j (by omega) h
  by_cases h : j<240
  · exact block4 j (by omega) h
  by_cases h : j<288
  · exact block5 j (by omega) h
  by_cases h : j<336
  · exact block6 j (by omega) h
  exact block7 j (by omega) hj

#print axioms all_joint_chunks
end ConvexUnfolding.SectionJ.Canonical.PureKeys
