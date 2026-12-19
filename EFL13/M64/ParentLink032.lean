module
public import EFL13.M64.AssemblyCore
public import Mathlib.Tactic.FinCases
public import EFL13.M64.Parent032
public import EFL13.M64.Parent033
public import EFL13.M64.Parent034
public import EFL13.M64.Parent035
public import EFL13.M64.Parent036
public import EFL13.M64.Parent037
public import EFL13.M64.Parent038
public import EFL13.M64.Parent039
public import EFL13.M64.Parent040
public import EFL13.M64.Parent041
public import EFL13.M64.Parent042
public import EFL13.M64.Parent043
public import EFL13.M64.Parent044
public import EFL13.M64.Parent045
public import EFL13.M64.Parent046
public import EFL13.M64.Parent047
@[expose] public section

namespace EFL64Assembly.ParentLink032
theorem covered : CoversRange EFL64Geometry.ParentCoverage 32 48 := by
  refine fromOffset (Goal := EFL64Geometry.ParentCoverage) (lo := 32) (width := 16) (by decide) ?_
  intro j
  fin_cases j
  · exact EFL64Geometry.Parent032.covered
  · exact EFL64Geometry.Parent033.covered
  · exact EFL64Geometry.Parent034.covered
  · exact EFL64Geometry.Parent035.covered
  · exact EFL64Geometry.Parent036.covered
  · exact EFL64Geometry.Parent037.covered
  · exact EFL64Geometry.Parent038.covered
  · exact EFL64Geometry.Parent039.covered
  · exact EFL64Geometry.Parent040.covered
  · exact EFL64Geometry.Parent041.covered
  · exact EFL64Geometry.Parent042.covered
  · exact EFL64Geometry.Parent043.covered
  · exact EFL64Geometry.Parent044.covered
  · exact EFL64Geometry.Parent045.covered
  · exact EFL64Geometry.Parent046.covered
  · exact EFL64Geometry.Parent047.covered

end EFL64Assembly.ParentLink032
