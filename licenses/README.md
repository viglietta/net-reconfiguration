# Sources and licenses

The [verification guide](../VERIFY.md#contributions-and-sources) describes the contributions to this result. [NOTICE](../NOTICE) gives the attribution for the external proofs.

## Bundled libraries

The [Vendor](../Vendor/) directory contains the required library sources. [Complexity](../Vendor/Complexity/) and [ConvexUnfolding](../Vendor/ConvexUnfolding/) come from the revision of Robert D. Barish’s formalization linked below.

| Library | License |
| --- | --- |
| [Robert D. Barish, Convex Polyhedron Edge Unfolding Complexity](https://github.com/RBarish-UTokyo/Convex-Polyhedron-Edge-Unfolding-Complexity/tree/677dfa5392cb638bca0f3b88beebcb65cc6cf3a5) | [Apache 2.0](../LICENSE-Barish) |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | [Mathlib.txt](Mathlib.txt) |
| [Plausible](https://github.com/leanprover-community/plausible) | [Plausible.txt](Plausible.txt) |
| [LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient) | [LeanSearchClient.txt](LeanSearchClient.txt) |
| [ImportGraph](https://github.com/leanprover-community/import-graph) | [ImportGraph.txt](ImportGraph.txt) |
| [ProofWidgets](https://github.com/leanprover-community/ProofWidgets4) | [ProofWidgets.txt](ProofWidgets.txt) |
| [Aesop](https://github.com/leanprover-community/aesop) | [Aesop.txt](Aesop.txt) |
| [Qq](https://github.com/leanprover-community/quote4) | [Qq.txt](Qq.txt) |
| [Batteries](https://github.com/leanprover-community/batteries) | [Batteries.txt](Batteries.txt) |

## Adapted proofs

[BoxController](../Bridge/BoxController.lean), [BoxSimulation](../Bridge/BoxSimulation.lean) and [GuardedMacros](../Bridge/GuardedMacros.lean) adapt Barish’s proofs of stack-machine simulation in [StackCompiler](../Vendor/Complexity/StackCompiler.lean), [StackPop](../Vendor/Complexity/StackPop.lean) and [StackSimulation](../Vendor/Complexity/StackSimulation.lean).

The following 31 additional modules adapt Barish’s work for single-cut exchanges. Each file carries its own attribution.

[Calibration](../Bridge/Calibration.lean) · [ChainBaseline](../Bridge/ChainBaseline.lean) · [ChainDevelopment](../Bridge/ChainDevelopment.lean) · [ChainHelperGrad](../Bridge/ChainHelperGrad.lean) · [ChainPlacement](../Bridge/ChainPlacement.lean) · [CornerBounds](../Bridge/CornerBounds.lean) · [Displacement](../Bridge/Displacement.lean) · [DrawingFull](../Bridge/DrawingFull.lean) · [EmitAxisTransfer](../Bridge/EmitAxisTransfer.lean) · [EmitFixedError](../Bridge/EmitFixedError.lean) · [EmitFixedSlots](../Bridge/EmitFixedSlots.lean) · [EmitFixedValue](../Bridge/EmitFixedValue.lean) · [EmitFlux](../Bridge/EmitFlux.lean) · [GuardBox](../Bridge/GuardBox.lean) · [GuardGeometry](../Bridge/GuardGeometry.lean) · [GuardScores](../Bridge/GuardScores.lean) · [LocalSigns](../Bridge/LocalSigns.lean) · [MixedLimit](../Bridge/MixedLimit.lean) · [NominalReserve](../Bridge/NominalReserve.lean) · [RootCut](../Bridge/RootCut.lean) · [WithinBinding](../Bridge/WithinBinding.lean) · [WithinCarried](../Bridge/WithinCarried.lean) · [WithinFinite](../Bridge/WithinFinite.lean) · [WithinGauge](../Bridge/WithinGauge.lean) · [WithinHeights](../Bridge/WithinHeights.lean) · [WithinMargins](../Bridge/WithinMargins.lean) · [WithinMoving](../Bridge/WithinMoving.lean) · [WithinPlacement](../Bridge/WithinPlacement.lean) · [WithinResult](../Bridge/WithinResult.lean) · [WithinRows](../Bridge/WithinRows.lean) · [WithinTables](../Bridge/WithinTables.lean)

In [Layout.lean](../Vendor/ConvexUnfolding/Nets/Heights/Layout.lean), the recursion limit is raised locally to 16000 for the proof of `reflect_det` under Lean 4.37.1.

## Static widget files

[Vendor/widget/js](../Vendor/widget/js) contains the five text resources included by the imported ProofWidgets modules. The [ofRpcMethod.js](../Vendor/widget/js/ofRpcMethod.js) bundle includes code from [react-fast-compare](https://github.com/FormidableLabs/react-fast-compare). Its [MIT notice](react-fast-compare.txt) is included here. Lean reads the files as strings. No JavaScript runtime or package installation is required for verification.

The [pinned Lean toolchain](../lean-toolchain), including its standard library and Lake, is the only external installation needed. It is distributed separately.

[Research announcement](../README.md) · [Checking the proof](../VERIFY.md)
