module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoCells
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuoSearch
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J5K400
open Finset LL
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def edges : List ℕ := [40, 72, 5, 20, 24, 34, 66, 132, 160, 192, 257, 258, 3, 17, 68, 18, 33, 36, 48, 80, 129, 136, 10, 65, 130]
def live : ℕ := 0x1
def bits : List ℕ := []
def table : Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (1 * (9*x.1.val + x.2.val))) &&& live

theorem solved : Success w5 8 p5 4 0 0 :=
  byBank (E:=edges) (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.J5K400
