import PackageView
import Julia2Lean.Import.Summary

/-! # Functions of DynamicExpressions, for every tree

`f.agrees` ties each function to the interpreter, which runs the package's own lowered code. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

julia_function hasops (t : Tree) := Package.world Package.hasops
julia_function hasconst (t : Tree) := Package.world Package.hasconst
julia_function same (s t : Tree) := Package.world Package.same
julia_function nodes (t : Tree) := Package.world Package.nodes
julia_function depth (t : Tree) := Package.world Package.depth
julia_function constants (t : Tree) := Package.world Package.constants
