module
public import Mathlib.Tactic.FinCases
public import EFL13.M33Three.TenQuartet33R06P524.InkColumns000
public import EFL13.M33Three.TenQuartet33R06P524.InkColumns008
public import EFL13.M33Three.TenQuartet33R06P524.InkColumns016
public import EFL13.M33Three.TenQuartet33R06P524.InkColumns024
public import EFL13.M33Three.TenQuartet33R06P524.InkColumns032
public import EFL13.M33Three.TenQuartet33R06P524.InkColumns040
public import EFL13.M33Three.TenQuartet33R06P524.InkColumns048
public import EFL13.M33Three.TenQuartet33R06P524.InkColumns056

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P524
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem inkColumns (i : Fin xs.size) : fastCols[i.val]! = planes plans i := by
  change Fin 57 at i
  fin_cases i
  · exact packedColumn0
  · exact packedColumn1
  · exact packedColumn2
  · exact packedColumn3
  · exact packedColumn4
  · exact packedColumn5
  · exact packedColumn6
  · exact packedColumn7
  · exact packedColumn8
  · exact packedColumn9
  · exact packedColumn10
  · exact packedColumn11
  · exact packedColumn12
  · exact packedColumn13
  · exact packedColumn14
  · exact packedColumn15
  · exact packedColumn16
  · exact packedColumn17
  · exact packedColumn18
  · exact packedColumn19
  · exact packedColumn20
  · exact packedColumn21
  · exact packedColumn22
  · exact packedColumn23
  · exact packedColumn24
  · exact packedColumn25
  · exact packedColumn26
  · exact packedColumn27
  · exact packedColumn28
  · exact packedColumn29
  · exact packedColumn30
  · exact packedColumn31
  · exact packedColumn32
  · exact packedColumn33
  · exact packedColumn34
  · exact packedColumn35
  · exact packedColumn36
  · exact packedColumn37
  · exact packedColumn38
  · exact packedColumn39
  · exact packedColumn40
  · exact packedColumn41
  · exact packedColumn42
  · exact packedColumn43
  · exact packedColumn44
  · exact packedColumn45
  · exact packedColumn46
  · exact packedColumn47
  · exact packedColumn48
  · exact packedColumn49
  · exact packedColumn50
  · exact packedColumn51
  · exact packedColumn52
  · exact packedColumn53
  · exact packedColumn54
  · exact packedColumn55
  · exact packedColumn56
end EFL13M33Three.TenQuartet33R06P524
