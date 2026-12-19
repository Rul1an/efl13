module
public import EFL13.M64.AssemblyCore
public import Mathlib.Tactic.FinCases
public import EFL13.M64.Parent096
public import EFL13.M64.Parent097
public import EFL13.M64.Parent098
public import EFL13.M64.Parent099
public import EFL13.M64.Parent100
public import EFL13.M64.Parent101
public import EFL13.M64.Parent102
public import EFL13.M64.Parent103
public import EFL13.M64.Parent104
public import EFL13.M64.Parent105
public import EFL13.M64.Parent106
public import EFL13.M64.Parent107
public import EFL13.M64.Parent108
public import EFL13.M64.Parent109
public import EFL13.M64.Parent110
public import EFL13.M64.Parent111
@[expose] public section

namespace EFL64Assembly.ParentLink096
theorem covered : CoversRange EFL64Geometry.ParentCoverage 96 112 := by
  refine fromOffset (Goal := EFL64Geometry.ParentCoverage) (lo := 96) (width := 16) (by decide) ?_
  intro j
  fin_cases j
  · exact EFL64Geometry.Parent096.covered
  · exact EFL64Geometry.Parent097.covered
  · exact EFL64Geometry.Parent098.covered
  · exact EFL64Geometry.Parent099.covered
  · exact EFL64Geometry.Parent100.covered
  · exact EFL64Geometry.Parent101.covered
  · exact EFL64Geometry.Parent102.covered
  · exact EFL64Geometry.Parent103.covered
  · exact EFL64Geometry.Parent104.covered
  · exact EFL64Geometry.Parent105.covered
  · exact EFL64Geometry.Parent106.covered
  · exact EFL64Geometry.Parent107.covered
  · exact EFL64Geometry.Parent108.covered
  · exact EFL64Geometry.Parent109.covered
  · exact EFL64Geometry.Parent110.covered
  · exact EFL64Geometry.Parent111.covered

end EFL64Assembly.ParentLink096
