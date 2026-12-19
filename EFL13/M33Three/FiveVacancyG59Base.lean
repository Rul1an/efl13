module
public import EFL13.M33Three.FiveVacancyClause

@[expose] public section
namespace EFL13M33Three.Vacancy.G59
open EFLOuter8 EFLMask
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000
def blocks : List Nat := [7, 25, 42, 196, 33, 65, 129, 18, 66, 130, 12, 20, 36, 72, 136, 48, 80, 144, 96, 160]
theorem valid : blocks.length = 20 := by decide +kernel
end EFL13M33Three.Vacancy.G59
