module
public import EFL13.M64.AssemblyCore
public import Mathlib.Tactic.FinCases
public import EFL13.M64.Parent080
public import EFL13.M64.Parent081
public import EFL13.M64.Parent082
public import EFL13.M64.Parent083
public import EFL13.M64.Parent084
public import EFL13.M64.Parent085
public import EFL13.M64.Parent086
public import EFL13.M64.Parent087
public import EFL13.M64.Parent088
public import EFL13.M64.Parent089
public import EFL13.M64.Parent090
public import EFL13.M64.Parent091
public import EFL13.M64.Parent092
public import EFL13.M64.Parent093
public import EFL13.M64.Parent094
public import EFL13.M64.Parent095
@[expose] public section

namespace EFL64Assembly.ParentLink080
theorem covered : CoversRange EFL64Geometry.ParentCoverage 80 96 := by
  refine fromOffset (Goal := EFL64Geometry.ParentCoverage) (lo := 80) (width := 16) (by decide) ?_
  intro j
  fin_cases j
  · exact EFL64Geometry.Parent080.covered
  · exact EFL64Geometry.Parent081.covered
  · exact EFL64Geometry.Parent082.covered
  · exact EFL64Geometry.Parent083.covered
  · exact EFL64Geometry.Parent084.covered
  · exact EFL64Geometry.Parent085.covered
  · exact EFL64Geometry.Parent086.covered
  · exact EFL64Geometry.Parent087.covered
  · exact EFL64Geometry.Parent088.covered
  · exact EFL64Geometry.Parent089.covered
  · exact EFL64Geometry.Parent090.covered
  · exact EFL64Geometry.Parent091.covered
  · exact EFL64Geometry.Parent092.covered
  · exact EFL64Geometry.Parent093.covered
  · exact EFL64Geometry.Parent094.covered
  · exact EFL64Geometry.Parent095.covered

end EFL64Assembly.ParentLink080
