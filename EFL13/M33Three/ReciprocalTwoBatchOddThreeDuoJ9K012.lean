module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoCells
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoSearch
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J9K012
open Finset LL
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def edges : List ℕ := [40, 132, 192, 6, 9, 10, 24, 33, 80, 129, 160, 257, 17, 18, 20, 66, 68, 3, 48, 72, 130, 5, 34]
def live : ℕ := 0x1f
def bits : List ℕ := [(recBits% 8 0x1cd8863611c),
  (recBits% 9 0x35cacce21105),
  (recBits% 9 0x391c5dd6e967),
  0x0,
  0x0,
  (recBits% 8 0x1817f353332),
  (recBits% 8 0x1a8a68b8987),
  (recBits% 9 0x30468b419ece),
  (recBits% 9 0x35b8c41ddeec),
  (recBits% 9 0x36fb358e7537),
  0x2000000400000000000000002c000000,
  (recBits% 8 0x1a58a603634),
  (recBits% 9 0x319773ad52a7),
  (recBits% 9 0x35a9ccda38ed),
  (recBits% 9 0x38fc7632db65)]
def table : Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (5 * (9*x.1.val + x.2.val))) &&& live

theorem solved : Success w9 3 p9 0 1 2 :=
  byBank (E:=edges) (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J9K012
