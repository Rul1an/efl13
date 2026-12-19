module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W5
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W5.K310
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def live : ℕ := 0xffffffffffff
def bits : List ℕ := [(recBits% 12 0x1b1596088886f86e86d86a85684e8097eb65864e64d56556255c55b5575554164003fc3f93f83f73f63f129c29b28f28228127d27a27427327202702402302102001a01901401300f),
  (recBits% 12 0x1c8fc83c7ec7cc65c59c4db6eb65b4fb4db49b46b42b40b3ab34b29b28b1ab1198d98897697596896796389b88b87e87b86285785485285184c7f065765664f56c56155a4033f4290),
  (recBits% 12 0x1e9fe9ce9be99e97e95e93e92e79e74e0ee0ae08e04e00dfedf3df1defdebde8de5de2de1d9dd9cd8dd8cc79c75c63c4fc4ac48c46c3ac37c36c30b6db61b54b4eb36b2bb27882880),
  0x0,
  0x0]
def table : X3.Duo.Flags := fun i r x =>
  ((bits.getD (5*i+r) 0) >>> (48 * (9*x.1.val + x.2.val))) &&& live

theorem solved : SlimCells.Success w5 p edges 3 1 0 :=
  SlimCells.byBank (live:=live) (F:=table)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W5.K310
