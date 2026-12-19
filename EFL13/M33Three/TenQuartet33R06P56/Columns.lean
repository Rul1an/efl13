module
public import Mathlib.Tactic.FinCases
public import EFL13.M33Three.TenQuartet33R06P56.Cols000
public import EFL13.M33Three.TenQuartet33R06P56.Cols004
public import EFL13.M33Three.TenQuartet33R06P56.Cols008
public import EFL13.M33Three.TenQuartet33R06P56.Cols012
public import EFL13.M33Three.TenQuartet33R06P56.Cols016
public import EFL13.M33Three.TenQuartet33R06P56.Cols020
public import EFL13.M33Three.TenQuartet33R06P56.Cols024
public import EFL13.M33Three.TenQuartet33R06P56.Cols028
public import EFL13.M33Three.TenQuartet33R06P56.Cols032

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P56
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem exactCols (i : Fin 36) : cols[i.val]! = planes plans i := by
  fin_cases i
  · exact column0
  · exact column1
  · exact column2
  · exact column3
  · exact column4
  · exact column5
  · exact column6
  · exact column7
  · exact column8
  · exact column9
  · exact column10
  · exact column11
  · exact column12
  · exact column13
  · exact column14
  · exact column15
  · exact column16
  · exact column17
  · exact column18
  · exact column19
  · exact column20
  · exact column21
  · exact column22
  · exact column23
  · exact column24
  · exact column25
  · exact column26
  · exact column27
  · exact column28
  · exact column29
  · exact column30
  · exact column31
  · exact column32
  · exact column33
  · exact column34
  · exact column35
end EFL13M33Three.TenQuartet33R06P56
