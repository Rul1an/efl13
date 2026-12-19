module
public import EFL13.M33Three.TenQuartet33R01P2060.Rows000
public import EFL13.M33Three.TenQuartet33R01P2060.Rows004
public import EFL13.M33Three.TenQuartet33R01P2060.Rows008
public import EFL13.M33Three.TenQuartet33R01P2060.Rows012
public import EFL13.M33Three.TenQuartet33R01P2060.Rows016
public import EFL13.M33Three.TenQuartet33R01P2060.Rows020

@[expose] public section
namespace EFL13M33Three.TenQuartet33R01P2060
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem exactRows (i : Fin xs.size) : checkRow xs plans matrix i=true := by
  change Fin 23 at i
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
end EFL13M33Three.TenQuartet33R01P2060
