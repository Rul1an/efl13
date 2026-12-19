module
public import EFL13.M33Three.TenQuartet33R03P28.Lanes000
public import EFL13.M33Three.TenQuartet33R03P28.Lanes008
public import EFL13.M33Three.TenQuartet33R03P28.Lanes016
public import EFL13.M33Three.TenQuartet33R03P28.Verified

@[expose] public section
namespace EFL13M33Three.TenQuartet33R03P28
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 6 matrix strips i=true := by
  change Fin 24 at i
  fin_cases i
  · exact lane0
  · exact lane1
  · exact lane2
  · exact lane3
  · exact lane4
  · exact lane5
  · exact lane6
  · exact lane7
  · exact lane8
  · exact lane9
  · exact lane10
  · exact lane11
  · exact lane12
  · exact lane13
  · exact lane14
  · exact lane15
  · exact lane16
  · exact lane17
  · exact lane18
  · exact lane19
  · exact lane20
  · exact lane21
  · exact lane22
  · exact lane23
end EFL13M33Three.TenQuartet33R03P28
