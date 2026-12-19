module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Facts
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Book4300
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Book4210
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Book4111
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Book3310
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Book3220
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Book3211
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Book2221
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y10
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allBook : Book kit data bundle :=
  dispatch kit data bundle book4300 book4210 book4111 book3310 book3220 book3211 book2221
theorem allPending : kit.Pending bundle := pending kit data bundle allFacts allBook

end EFL13M33Three.QuadNine.OddFour.Tables.Y10
