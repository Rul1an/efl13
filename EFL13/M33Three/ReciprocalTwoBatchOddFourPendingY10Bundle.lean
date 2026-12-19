module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Pack43
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Pack42
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Pack41
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Pack33
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Pack32
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Pack22
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y10
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def bundle : Slim.Kit.Bundle := fun a b =>
  match a, b with
  | 4,3 => pack43
  | 4,2 => pack42
  | 4,1 => pack41
  | 3,3 => pack33
  | 3,2 => pack32
  | 2,2 => pack22
  | _,_ => []
theorem pair32 : bundle 3 2 = pack32 := rfl

end EFL13M33Three.QuadNine.OddFour.Tables.Y10
