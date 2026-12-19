module
public import EFL13.QuadHall.Check
public import EFL13.QuadHallSets.R000C00
public import EFL13.QuadHallSets.R000C01
public import EFL13.QuadHallSets.R000C02
public import EFL13.QuadHallSets.R000C03
public import EFL13.QuadHallSets.R000C04
public import EFL13.QuadHallSets.R000C05
public import EFL13.QuadHallSets.R000C06
public import EFL13.QuadHallSets.R000C07
public import EFL13.QuadHallSets.R000C08
@[expose] public section
open EFLM31One EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace EFLQuadHallSets.R000
def plans : List Cert := R000C00.plans ++ R000C01.plans ++ R000C02.plans ++ R000C03.plans ++ R000C04.plans ++ R000C05.plans ++ R000C06.plans ++ R000C07.plans ++ R000C08.plans ++ []
theorem done : EFLQuadHall.rootGood [3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] := by
  apply of_list _ plans
  · simp only [plans,List.all_append,List.all_nil,Bool.and_true,R000C00.checked,R000C01.checked,R000C02.checked,R000C03.checked,R000C04.checked,R000C05.checked,R000C06.checked,R000C07.checked,R000C08.checked]
  · decide +kernel
end EFLQuadHallSets.R000
