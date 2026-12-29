import PackageView
import Julia2Lean.Import.Summary

/-! # The constructors of DynamicExpressions, for every argument -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Build
julia_function const (val : Float) := Package.world Package.constant
julia_function var (feature : UInt16) := Package.world Package.variable
julia_function unary (op : UInt8) (l : Tree) := Package.world Package.unary
julia_function binary (op : UInt8) (l r : Tree) := Package.world Package.binary
end Build
