module
public import Mathlib.Tactic.FinCases
public import EFL13.M33Three.TenQuartet33R00P2568.InkColumns000
public import EFL13.M33Three.TenQuartet33R00P2568.InkColumns008
public import EFL13.M33Three.TenQuartet33R00P2568.InkColumns016

@[expose] public section
namespace EFL13M33Three.TenQuartet33R00P2568
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem inkColumns (i : Fin xs.size) : fastCols[i.val]! = planes plans i := by
  change Fin 18 at i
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
end EFL13M33Three.TenQuartet33R00P2568
