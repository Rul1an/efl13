module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoCells
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoSearch
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J9K310
open Finset LL
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def edges : List ℕ := [40, 132, 192, 6, 9, 10, 24, 33, 80, 129, 160, 257, 17, 18, 20, 66, 68, 3, 48, 72, 130, 5, 34]
def live : ℕ := 0xffffffffff
def bits : List ℕ := [(recBits% 12 0x19b283b77877267f66e66b66854c54154053853145f45d44b4474424053fe3fd3fc3ef3e931e31a3193173163141b31a21a119c19b0d60d50d00cd0cc),
  (recBits% 12 0x1b3db38b34b1fae6ae3ae2accacaac89cf9ba9b38e48e28e18c68c58c183282d82977076f76b68f68568167c67967867767354e53d53653444e40b3f0),
  (recBits% 12 0x1c9ec97c93c91c89c88c81c7ac74c70c64c5dc5ac58bb7bb5bafba9ba6b97b94b93b8cb88b85b83b82b76b75b72b3eb39ace9c29c082f82b77b76d76c),
  0x0,
  0x0]
def table : Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (40 * (9*x.1.val + x.2.val))) &&& live

theorem solved : Success w9 3 p9 3 1 0 :=
  byBank (E:=edges) (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J9K310
