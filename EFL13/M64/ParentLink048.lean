module
public import EFL13.M64.AssemblyCore
public import Mathlib.Tactic.FinCases
public import EFL13.M64.Parent048
public import EFL13.M64.Parent049
public import EFL13.M64.Parent050
public import EFL13.M64.Parent051
public import EFL13.M64.Parent052
public import EFL13.M64.Parent053
public import EFL13.M64.Parent054
public import EFL13.M64.Parent055
public import EFL13.M64.Parent056
public import EFL13.M64.Parent057
public import EFL13.M64.Parent058
public import EFL13.M64.Parent059
public import EFL13.M64.Parent060
public import EFL13.M64.Parent061
public import EFL13.M64.Parent062
public import EFL13.M64.Parent063
@[expose] public section

namespace EFL64Assembly.ParentLink048
theorem covered : CoversRange EFL64Geometry.ParentCoverage 48 64 := by
  refine fromOffset (Goal := EFL64Geometry.ParentCoverage) (lo := 48) (width := 16) (by decide) ?_
  intro j
  fin_cases j
  · exact EFL64Geometry.Parent048.covered
  · exact EFL64Geometry.Parent049.covered
  · exact EFL64Geometry.Parent050.covered
  · exact EFL64Geometry.Parent051.covered
  · exact EFL64Geometry.Parent052.covered
  · exact EFL64Geometry.Parent053.covered
  · exact EFL64Geometry.Parent054.covered
  · exact EFL64Geometry.Parent055.covered
  · exact EFL64Geometry.Parent056.covered
  · exact EFL64Geometry.Parent057.covered
  · exact EFL64Geometry.Parent058.covered
  · exact EFL64Geometry.Parent059.covered
  · exact EFL64Geometry.Parent060.covered
  · exact EFL64Geometry.Parent061.covered
  · exact EFL64Geometry.Parent062.covered
  · exact EFL64Geometry.Parent063.covered

end EFL64Assembly.ParentLink048
