module
public import EFL13.M64.AssemblyCore
public import Mathlib.Tactic.FinCases
public import EFL13.M64.Parent000
public import EFL13.M64.Parent001
public import EFL13.M64.Parent002
public import EFL13.M64.Parent003
public import EFL13.M64.Parent004
public import EFL13.M64.Parent005
public import EFL13.M64.Parent006
public import EFL13.M64.Parent007
public import EFL13.M64.Parent008
public import EFL13.M64.Parent009
public import EFL13.M64.Parent010
public import EFL13.M64.Parent011
public import EFL13.M64.Parent012
public import EFL13.M64.Parent013
public import EFL13.M64.Parent014
public import EFL13.M64.Parent015
@[expose] public section

namespace EFL64Assembly.ParentLink000
theorem covered : CoversRange EFL64Geometry.ParentCoverage 0 16 := by
  refine fromOffset (Goal := EFL64Geometry.ParentCoverage) (lo := 0) (width := 16) (by decide) ?_
  intro j
  fin_cases j
  · exact EFL64Geometry.Parent000.covered
  · exact EFL64Geometry.Parent001.covered
  · exact EFL64Geometry.Parent002.covered
  · exact EFL64Geometry.Parent003.covered
  · exact EFL64Geometry.Parent004.covered
  · exact EFL64Geometry.Parent005.covered
  · exact EFL64Geometry.Parent006.covered
  · exact EFL64Geometry.Parent007.covered
  · exact EFL64Geometry.Parent008.covered
  · exact EFL64Geometry.Parent009.covered
  · exact EFL64Geometry.Parent010.covered
  · exact EFL64Geometry.Parent011.covered
  · exact EFL64Geometry.Parent012.covered
  · exact EFL64Geometry.Parent013.covered
  · exact EFL64Geometry.Parent014.covered
  · exact EFL64Geometry.Parent015.covered

end EFL64Assembly.ParentLink000
