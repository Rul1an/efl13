module
public import EFL13.M33Three.TenQuartet33R03P28.Min000_001
public import EFL13.M33Three.TenQuartet33R03P28.Min001_002
public import EFL13.M33Three.TenQuartet33R03P28.Min001_022
public import EFL13.M33Three.TenQuartet33R03P28.Min002_003
public import EFL13.M33Three.TenQuartet33R03P28.Min002_022
public import EFL13.M33Three.TenQuartet33R03P28.Min009_010
public import EFL13.M33Three.TenQuartet33R03P28.Min010_011
public import EFL13.M33Three.TenQuartet33R03P28.Min012_013
public import EFL13.M33Three.TenQuartet33R03P28.Min013_014
public import EFL13.M33Three.TenQuartet33R03P28.Min016_017
public import EFL13.M33Three.TenQuartet33R03P28.Min018_019
public import EFL13.M33Three.TenQuartet33R03P28.Min019_020
public import EFL13.M33Three.TenQuartet33R03P28.CheckedLanes
public import EFL13.M33Three.TenQuartet33R03P28.Actions

@[expose] public section
namespace EFL13M33Three.TenQuartet33R03P28
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open Triangle.Packed.Least
theorem doneAll (i : Fin xs.size) : Done xs.size 6 5 matrix strips ops i := by
  change Fin 24 at i
  fin_cases i
  · exact Or.inr min0_1
  · exact Or.inr (glue min1_2 min1_22)
  · exact Or.inr (glue min2_3 min2_22)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr min9_10
  · exact Or.inr min10_11
  · exact skipped (by decide +kernel)
  · exact Or.inr min12_13
  · exact Or.inr min13_14
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr min16_17
  · exact skipped (by decide +kernel)
  · exact Or.inr min18_19
  · exact Or.inr min19_20
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
end EFL13M33Three.TenQuartet33R03P28
