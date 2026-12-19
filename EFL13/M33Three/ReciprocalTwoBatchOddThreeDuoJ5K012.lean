module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoCells
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoSearch
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J5K012
open Finset LL
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def edges : List ℕ := [40, 72, 5, 20, 24, 34, 66, 132, 160, 192, 257, 258, 3, 17, 68, 18, 33, 36, 48, 80, 129, 136, 10, 65, 130]
def live : ℕ := 0x3f
def bits : List ℕ := [(recBits% 9 0x62aef36110200f),
  (recBits% 9 0x73f73b74f17893),
  (recBits% 9 0x7adc6e1f0b4771),
  0x0,
  0x0,
  (recBits% 8 0x1956e4645420d),
  (recBits% 8 0x1edecb990706d),
  (recBits% 9 0x67b3b8b3ad70b4),
  (recBits% 9 0x6e14fa6ce67118),
  (recBits% 9 0x7afc1d05ca974a),
  (recBits% 8 0x1ba94926f4311),
  (recBits% 8 0x1eabeb7b69171),
  (recBits% 9 0x675178a3b97eb5),
  (recBits% 9 0x7439eb7d3a9919),
  (recBits% 9 0x78fc0dfefb79b7)]
def table : Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (6 * (9*x.1.val + x.2.val))) &&& live

theorem solved : Success w5 8 p5 0 1 2 :=
  byBank (E:=edges) (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J5K012
