module
public import EFL13.M64.AssemblyCore
public import Mathlib.Tactic.FinCases
public import EFL13.M64.Parent240
public import EFL13.M64.Parent241
public import EFL13.M64.Parent242
public import EFL13.M64.Parent243
public import EFL13.M64.Parent244
public import EFL13.M64.Parent245
public import EFL13.M64.Parent246
public import EFL13.M64.Parent247
public import EFL13.M64.Parent248
public import EFL13.M64.Parent249
@[expose] public section

namespace EFL64Assembly.ParentLink240
theorem covered : CoversRange EFL64Geometry.ParentCoverage 240 250 := by
  refine fromOffset (Goal := EFL64Geometry.ParentCoverage) (lo := 240) (width := 10) (by decide) ?_
  intro j
  fin_cases j
  · exact EFL64Geometry.Parent240.covered
  · exact EFL64Geometry.Parent241.covered
  · exact EFL64Geometry.Parent242.covered
  · exact EFL64Geometry.Parent243.covered
  · exact EFL64Geometry.Parent244.covered
  · exact EFL64Geometry.Parent245.covered
  · exact EFL64Geometry.Parent246.covered
  · exact EFL64Geometry.Parent247.covered
  · exact EFL64Geometry.Parent248.covered
  · exact EFL64Geometry.Parent249.covered

end EFL64Assembly.ParentLink240
