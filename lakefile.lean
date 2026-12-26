import Lake
open Lake DSL

package NetReconfiguration where
  moreLeanArgs := #["-j1"]

lean_lib Mathlib where
  srcDir := "Vendor"
  globs := #[.submodules `Mathlib]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`maxSynthPendingDepth, .ofNat 3⟩]

lean_lib Support where
  srcDir := "Vendor"
  globs := #[
    .andSubmodules `Aesop,
    .submodules `Batteries,
    .submodules `ImportGraph,
    .andSubmodules `LeanSearchClient,
    .andSubmodules `Plausible,
    .submodules `ProofWidgets,
    .andSubmodules `Qq]

lean_lib Barish where
  srcDir := "Vendor"
  globs := #[
    .submodules `Complexity,
    .submodules `ConvexUnfolding]

@[default_target]
lean_lib NetCompleteness where
  globs := #[
    .submodules `Bloom,
    .submodules `Blooming,
    .andSubmodules `Bridge,
    .one `GeoBuild,
    .one `GeoChecks,
    .one `GeoNecessity,
    .one `GeoRay,
    .one `GeoSupport,
    .one `GeoValid,
    .one `GeoZone,
    .one `Record,
    .one `RecordDecode,
    .one `RecordFields,
    .one `SampleCost,
    .one `SampleData,
    .one `SampleEnum,
    .one `SampleOrder,
    .one `SampleSigns,
    .one `SyntaxCheck,
    .one `TotalLanguage,
    .one `Validation,
    .one `ValidationIncidence,
    .one `ValidationLogic,
    .one `ValidationPoints,
    .one `ValidationRead,
    .one `ValidationSamples,
    .one `DistanceTransfer,
    .one `TriangleResults,
    .one `EndAccess,
    .one `EndLayers,
    .one `EndSolve,
    .one `EndSpace,
    .one `FlatAtlas,
    .one `FlatBound,
    .one `FlatCarry,
    .one `FlatDrawing,
    .one `FlatEquivalent,
    .one `FlatFaces,
    .one `FlatFollow,
    .one `FlatMarks,
    .one `FlatNet,
    .one `FlatPivot,
    .one `FlatReach,
    .one `FlatRules,
    .one `FlatScan,
    .one `FlatSurface,
    .one `Geometric,
    .one `GraphPairs,
    .one `HardGeometry,
    .one `HardHull,
    .one `HardTriangle,
    .one `HullBasis,
    .one `HullBound,
    .one `HullCorners,
    .one `HullFaces,
    .one `HullGap,
    .one `HullIncidence,
    .one `HullLabels,
    .one `HullSpec,
    .one `HullSupport,
    .one `HullSurface,
    .one `HullTree,
    .one `HullTreeDual,
    .one `HullVertex,
    .one `MeshCorrect,
    .one `MeshData,
    .one `MeshDepth,
    .one `MeshLayout,
    .one `MeshPlan,
    .one `MeshRead,
    .one `MeshTime,
    .one `NetCompleteness,
    .one `Pause,
    .one `ReachDrive,
    .one `ReachGeneric,
    .one `ReachMask,
    .one `ReachTick,
    .one `RouteAdjacency,
    .one `RouteExist,
    .one `RouteLocal,
    .one `RouteLocalContact,
    .one `RouteLocalOrder,
    .one `RouteLocalRigidity,
    .one `RouteParent,
    .one `RouteTree,
    .submodules `SingleCut,
    .one `TriArea,
    .one `TriCanonical,
    .one `TriEncode,
    .one `UniformInput,
    .one `UniformInteger,
    .one `WireBack,
    .one `WireData,
    .one `WirePlanes,
    .one `WireRead,
    .one `WireRows,
    .one `WireSolid,
    .one `WireTime]

@[default_target]
lean_lib Results

@[default_target]
lean_lib Audit
