module
public import EFL13.M33Three.ReciprocalOrbitCaseX4544001Part000
public import EFL13.M33Three.ReciprocalOrbitCaseX4544001Part004
public import EFL13.M33Three.ReciprocalOrbitCaseX4544001Part007
public import EFL13.M33Three.ReciprocalOrbitCaseX4544001Part010
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.OrbitX4544001
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem verified : Entry roots 5 4 4 := by
  apply viaOrbit painted path
  rw [index4,named]
  apply pruneFirst (oneFirst (a:=c0) (Y:=r4) (Z:=r4) row0)
  apply pruneFirst (oneFirst (a:=c1) (Y:=r4) (Z:=r4) row1)
  apply pruneFirst (oneFirst (a:=c2) (Y:=r4) (Z:=r4) row2)
  apply pruneFirst (oneFirst (a:=c3) (Y:=r4) (Z:=r4) row3)
  apply pruneFirst (oneFirst (a:=c4) (Y:=r4) (Z:=r4) row4)
  apply pruneFirst (oneFirst (a:=c5) (Y:=r4) (Z:=r4) row5)
  apply pruneFirst (oneFirst (a:=c6) (Y:=r4) (Z:=r4) row6)
  apply pruneFirst (oneFirst (a:=c7) (Y:=r4) (Z:=r4) row7)
  apply pruneFirst (a:=c8) (Y:=r4) (Z:=r4) row8
  apply pruneFirst (a:=c9) (Y:=r4) (Z:=r4) row9
  apply pruneFirst (a:=c10) (Y:=r4) (Z:=r4) row10
  exact lastFirst r4 r4
end EFL13M33Three.QuadNine.Walk10.OrbitX4544001
