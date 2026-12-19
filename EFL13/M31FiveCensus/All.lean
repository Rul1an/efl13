module
public import EFL13.M31FiveCensus.R00
public import EFL13.M31FiveCensus.R01
public import EFL13.M31FiveCensus.R02
public import EFL13.M31FiveCensus.R03
public import EFL13.M31FiveCensus.R04
public import EFL13.M31FiveCensus.R05
public import EFL13.M31FiveCensus.R06
public import EFL13.M31FiveCensus.R07
public import EFL13.M31FiveCensus.R08
public import EFL13.M31FiveCensus.R09
public import EFL13.M31FiveCensus.R10
public import EFL13.M31FiveCensus.R11
public import EFL13.M31FiveCensus.R12
public import EFL13.M31FiveCensus.R13
public import EFL13.M31FiveCensus.R14
public import EFL13.M31FiveCensus.R15
public import EFL13.M31FiveCensus.R16
public import EFL13.M31FiveCensus.R17
public import EFL13.M31FiveCensus.R18
public import EFL13.M31FiveCensus.R19
public import EFL13.M31FiveCensus.R20
public import EFL13.M31FiveCensus.R21
public import EFL13.M31FiveCensus.R22
public import EFL13.M31FiveCensus.R23
public import EFL13.M31FiveCensus.R24
public import EFL13.M31FiveCensus.R25
public import EFL13.M31FiveCensus.R26
public import EFL13.M31FiveCensus.R27
public import EFL13.M31FiveCensus.R28
public import EFL13.M31FiveCensus.R29
public import EFL13.M31FiveCensus.R30
public import EFL13.M31FiveCensus.R31
public import EFL13.M31FiveCensus.R32
public import EFL13.M31FiveCensus.R33
public import EFL13.M31FiveCensus.R34
public import EFL13.M31FiveCensus.R35
public import EFL13.M31FiveCensus.R36
public import EFL13.M31FiveCensus.R37
public import EFL13.M31FiveCensus.R38
public import EFL13.M31FiveCensus.R39
public import EFL13.M31FiveCensus.R40
public import EFL13.M31FiveCensus.R41
public import EFL13.M31FiveCensus.R42
public import EFL13.M31FiveCensus.R43
@[expose] public section
namespace EFLM31FiveCases
open EFLM31Five EFLM36Census
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def degrees : List (List Nat) := [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0], [4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0], [4, 4, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0], [4, 4, 4, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0], [4, 4, 4, 4, 2, 2, 2, 0, 0, 0, 0, 0, 0], [4, 4, 4, 4, 4, 2, 0, 0, 0, 0, 0, 0, 0], [6, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0], [6, 4, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0], [6, 4, 4, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0], [6, 4, 4, 4, 2, 2, 0, 0, 0, 0, 0, 0, 0], [6, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0], [6, 6, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0], [6, 6, 4, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0], [6, 6, 4, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0], [6, 6, 6, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0], [6, 6, 6, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0], [8, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0], [8, 4, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0], [8, 4, 4, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0], [8, 4, 4, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0], [8, 6, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0], [8, 6, 4, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0], [8, 6, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0], [8, 6, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [8, 8, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0], [8, 8, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [8, 8, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [10, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0], [10, 4, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0], [10, 4, 4, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0], [10, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0], [10, 6, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0], [10, 6, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [10, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [10, 8, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [10, 8, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [10, 10, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [12, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0], [12, 4, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0], [12, 4, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [12, 6, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [12, 6, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [12, 8, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [12, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
theorem all : ∀ ds ∈ roots 13 12 22, Root ds := by
  have exactList : roots 13 12 22 = degrees := by decide +kernel
  rw [exactList]
  apply mem_every
  exact ⟨R00.done,R01.done,R02.done,R03.done,R04.done,R05.done,R06.done,R07.done,R08.done,R09.done,R10.done,R11.done,R12.done,R13.done,R14.done,R15.done,R16.done,R17.done,R18.done,R19.done,R20.done,R21.done,R22.done,R23.done,R24.done,R25.done,R26.done,R27.done,R28.done,R29.done,R30.done,R31.done,R32.done,R33.done,R34.done,R35.done,R36.done,R37.done,R38.done,R39.done,R40.done,R41.done,R42.done,R43.done,True.intro⟩
end EFLM31FiveCases
