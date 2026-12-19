module
public import EFL13.M64.AssemblyCore
public import Mathlib.Tactic.FinCases
public import EFL13.M64.Parent192
public import EFL13.M64.Parent193
public import EFL13.M64.Parent194
public import EFL13.M64.Parent195
public import EFL13.M64.Parent196
public import EFL13.M64.Parent197
public import EFL13.M64.Parent198
public import EFL13.M64.Parent199
public import EFL13.M64.Parent200
public import EFL13.M64.Parent201
public import EFL13.M64.Parent202
public import EFL13.M64.Parent203
public import EFL13.M64.Parent204
public import EFL13.M64.Parent205
public import EFL13.M64.Parent206
public import EFL13.M64.Parent207
@[expose] public section

namespace EFL64Assembly.ParentLink192
theorem covered : CoversRange EFL64Geometry.ParentCoverage 192 208 := by
  refine fromOffset (Goal := EFL64Geometry.ParentCoverage) (lo := 192) (width := 16) (by decide) ?_
  intro j
  fin_cases j
  · exact EFL64Geometry.Parent192.covered
  · exact EFL64Geometry.Parent193.covered
  · exact EFL64Geometry.Parent194.covered
  · exact EFL64Geometry.Parent195.covered
  · exact EFL64Geometry.Parent196.covered
  · exact EFL64Geometry.Parent197.covered
  · exact EFL64Geometry.Parent198.covered
  · exact EFL64Geometry.Parent199.covered
  · exact EFL64Geometry.Parent200.covered
  · exact EFL64Geometry.Parent201.covered
  · exact EFL64Geometry.Parent202.covered
  · exact EFL64Geometry.Parent203.covered
  · exact EFL64Geometry.Parent204.covered
  · exact EFL64Geometry.Parent205.covered
  · exact EFL64Geometry.Parent206.covered
  · exact EFL64Geometry.Parent207.covered

end EFL64Assembly.ParentLink192
