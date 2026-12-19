module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoCells
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoSearch
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J9K102
open Finset LL
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def edges : List ℕ := [40, 132, 192, 6, 9, 10, 24, 33, 80, 129, 160, 257, 17, 18, 20, 66, 68, 3, 48, 72, 130, 5, 34]
def live : ℕ := 0xf
def bits : List ℕ := [0x20000000050000800000,
  (recBits% 8 0x1a5846e67),
  (recBits% 8 0x1e2d0bd6f),
  (recBits% 9 0x18f45e2ae0),
  (recBits% 9 0x1a1d06813e),
  0x20000010000000080000400000,
  (recBits% 8 0x1a487866d),
  (recBits% 8 0x1f8e1d2a7),
  (recBits% 9 0x18ec51f4bf),
  (recBits% 9 0x19449a4afb)]
def table : Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (4 * (9*x.1.val + x.2.val))) &&& live

theorem solved : Success w9 3 p9 1 0 2 :=
  byBank (E:=edges) (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J9K102
