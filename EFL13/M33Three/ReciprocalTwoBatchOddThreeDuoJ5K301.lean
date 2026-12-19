module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoCells
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoSearch
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J5K301
open Finset LL
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def edges : List ℕ := [40, 72, 5, 20, 24, 34, 66, 132, 160, 192, 257, 258, 3, 17, 68, 18, 33, 36, 48, 80, 129, 136, 10, 65, 130]
def live : ℕ := 0x7ff
def bits : List ℕ := [(recBits% 9 0xd2e10ca419f0f61f0f074381b),
  (recBits% 9 0xfef6bb1afd72b5558733d92c8),
  (recBits% 10 0x6a0992459023c809ff6dd575414d),
  (recBits% 10 0x700bfafabe2a9a9ea49865d909af),
  (recBits% 10 0x764d8b5fd0339ccb2fcb329c99fc)]
def table : Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (11 * (9*x.1.val + x.2.val))) &&& live

theorem solved : Success w5 8 p5 3 0 1 :=
  byBank (E:=edges) (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J5K301
