module
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Book2221Part000
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Book2221Part001
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y10
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book2221Join_1_3 : (win reps2 1 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head2221_1Unit head2221_2Unit
theorem book2221Join_0_3 : (win reps2 0 3).all (rowCheck kit data bundle 2 2 2 1) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head2221_0Unit book2221Join_1_3
theorem book2221 : (kit.heads 2).all (rowCheck kit data bundle 2 2 2 1) = true :=
  endAll (xs:=reps2) (n:=3) (by decide +kernel) book2221Join_0_3

end EFL13M33Three.QuadNine.OddFour.Tables.Y10
