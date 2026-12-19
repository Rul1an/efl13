module
public import EFL13.M33Three.FiveVacancyClause

@[expose] public section
namespace EFL13M33Three.Vacancy.G57
open EFLOuter8 EFLMask
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000
def blocks : List Nat := [7, 25, 42, 84, 33, 65, 129, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144, 96, 160, 192]
theorem valid : blocks.length = 20 := by decide +kernel
end EFL13M33Three.Vacancy.G57
