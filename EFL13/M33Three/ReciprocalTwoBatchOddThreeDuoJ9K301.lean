module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoCells
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoSearch
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J9K301
open Finset LL
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def edges : List ℕ := [40, 132, 192, 6, 9, 10, 24, 33, 80, 129, 160, 257, 17, 18, 20, 66, 68, 3, 48, 72, 130, 5, 34]
def live : ℕ := 0x1ff
def bits : List ℕ := [(recBits% 8 0x1f6f3e2af5c35343332),
  (recBits% 9 0x3d4d55ce5b2a732c4c461),
  (recBits% 10 0x6317f5f8759ab5c9313e4e8),
  (recBits% 10 0x6809ca709b6328c2006b530),
  (recBits% 10 0x6d8b56d0b2ecaa869ca4a85)]
def table : Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (9 * (9*x.1.val + x.2.val))) &&& live

theorem solved : Success w9 3 p9 3 0 1 :=
  byBank (E:=edges) (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J9K301
