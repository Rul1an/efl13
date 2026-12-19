module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoCells
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoSearch
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J5K102
open Finset LL
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def edges : List ℕ := [40, 72, 5, 20, 24, 34, 66, 132, 160, 192, 257, 258, 3, 17, 68, 18, 33, 36, 48, 80, 129, 136, 10, 65, 130]
def live : ℕ := 0xf
def bits : List ℕ := [0x100000000e00,
  (recBits% 8 0x19e7d4b48),
  (recBits% 8 0x1d2d17c7b),
  (recBits% 9 0x18abd1bcbb),
  (recBits% 9 0x19d4e25b17),
  0x9000002000000400000000000,
  (recBits% 8 0x19c7f7962),
  (recBits% 8 0x1d0b99f7a),
  (recBits% 8 0x1f5dfdcba),
  (recBits% 9 0x195ca650f6)]
def table : Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (4 * (9*x.1.val + x.2.val))) &&& live

theorem solved : Success w5 8 p5 1 0 2 :=
  byBank (E:=edges) (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J5K102
