import Results
import Lean.Util.FoldConsts

set_option maxHeartbeats 85000000 in
open Lean in
run_cmd do
  let env ← getEnv
  let mut pending : List Name := []
  let mut localCount : Nat := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if [`Bridge,`Bloom,`SingleCut,`Blooming,`Pause].any (·.isPrefixOf m) || !m.isAnonymous && m.getPrefix == Name.anonymous && !([`Init, `Std, `Lean, `Aesop, `Qq, `Plausible, `LeanSearchClient, `Pause, `Bridge].contains m) then
      for x in md.constNames do
        if let some (.thmInfo _) := env.find? x then
          localCount := localCount + 1
          pending := x :: pending
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  while !pending.isEmpty do
    let x := pending.head!
    pending := pending.tail
    if seen.contains x then continue
    seen := seen.insert x
    if let some decl := env.find? x then
      if let .axiomInfo _ := decl then
        axioms := axioms.insert x
        unless [`propext, `Classical.choice, `Quot.sound].contains x do
          throwError "Unapproved axiom {x}"
      for d in decl.getUsedConstantsAsSet do
        if !seen.contains d then pending := d :: pending
    else throwError "Missing declaration {x}"
  logInfo m!"Checked {localCount} theorem declarations and {seen.size} dependencies. Axioms {axioms.toList}"

#print axioms NetSpace.net_reconfiguration_pspace_complete
#print axioms NetSpace.simultaneous_reduction
#print axioms NetSpace.every_decider_is_pspace_hard
#print axioms NetSpace.complete
#print axioms NetSpace.uniform_membership
#print axioms NetSpace.Triangle.Input.graph_eq
#print axioms NetSpace.Triangle.Input.net_equivalence
#print axioms NetSpace.Triangle.Input.transitions
#print axioms NetSpace.Triangle.Input.polynomial_isomorphism
#print axioms NetSpace.Triangle.Input.integral
#print axioms NetSpace.Triangle.Input.dual_connected
#print axioms NetSpace.Triangle.Input.surface
#print axioms NetSpace.Triangle.complete
#print axioms NetSpace.Triangle.Input.represent
#print axioms NetSpace.Triangle.Input.geometry
#print axioms NetSpace.Triangle.Input.exact_incidence
#print axioms Bloom.Search.Binary.Turn.Can.reachable
#print axioms Bloom.Search.RealSpace.FlatNet.space
#print axioms Bridge.Geometric.complete
#print axioms Bridge.Geometric.reduction
#print axioms Bridge.Refinements.complete
#print axioms Bridge.Refinements.reduction
#print axioms Bridge.Refinements.pivot_distance
#print axioms Bridge.TwoRows.signed_hard
#print axioms Bridge.Metric.lower
#print axioms Bridge.Leaf.all_pairs
#print axioms Bridge.GraphPairs.tenfold
#print axioms Bridge.SizeGraph.graph_distance_size
#print axioms Bridge.Detour.measured
#print axioms Bridge.NetReconfiguration.theorem_one
#print axioms Bridge.NetReconfiguration.one_missing_cut_each_way
#print axioms Bridge.NetReconfiguration.theorem_two
#print axioms Bridge.NetReconfiguration.theorem_three
#print axioms Bridge.NetReconfiguration.marked_edge
#print axioms Bridge.NetReconfiguration.disconnected
#print axioms Bridge.NetReconfiguration.no_polynomial_bound
#print axioms Bridge.NetReconfiguration.many_common_cuts
#print axioms NetSpace.Results.theorem_one
#print axioms NetSpace.Results.theorem_two
#print axioms NetSpace.Results.theorem_three
#print axioms NetSpace.Results.marked_edge
#print axioms NetSpace.Results.no_polynomial_bound
#print axioms NetSpace.Results.one_missing_cut_each_way
#print axioms NetSpace.Results.disconnected
#print axioms NetSpace.Results.many_common_cuts
#print axioms NetSpace.Record.word_injective
#print axioms NetSpace.syntax_check
#print axioms NetSpace.Sampling.complete
#print axioms NetSpace.Sampling.samples_enum
#print axioms NetSpace.Geometry.valid_iff
#print axioms NetSpace.Validation.check_record
#print axioms NetSpace.total_membership
#print axioms NetSpace.netLanguage_iff
#print axioms NetSpace.malformed_rejected
#print axioms NetSpace.invalid_surface_rejected
#print axioms NetSpace.invalid_endpoints_rejected
