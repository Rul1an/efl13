module
public import EFL13.M33Three.ReciprocalOrbitCaseX4544010Part000
public import EFL13.M33Three.ReciprocalOrbitCaseX4544010Part002
public import EFL13.M33Three.ReciprocalOrbitCaseX4544010Part004
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.OrbitX4544010
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem verified : Entry roots 5 4 4 := by
  apply viaOrbit painted path
  rw [index4,named]
  apply pruneFirst (a:=c0) (Y:=r4) (Z:=r4) row0
  apply pruneFirst (a:=c1) (Y:=r4) (Z:=r4) row1
  apply pruneFirst (a:=c2) (Y:=r4) (Z:=r4) row2
  apply pruneFirst (a:=c3) (Y:=r4) (Z:=r4) row3
  apply pruneFirst (a:=c4) (Y:=r4) (Z:=r4) row4
  exact lastFirst r4 r4
end EFL13M33Three.QuadNine.Walk10.OrbitX4544010
