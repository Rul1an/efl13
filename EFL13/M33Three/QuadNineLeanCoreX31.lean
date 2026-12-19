module
public import EFL13.M33Three.QuadNineLeanCoreX31S00
public import EFL13.M33Three.QuadNineLeanCoreX31S01
public import EFL13.M33Three.QuadNineLeanCoreX31S02
public import EFL13.M33Three.QuadNineLeanCoreX31S03
public import EFL13.M33Three.QuadNineLeanCoreX31S04
public import EFL13.M33Three.QuadNineLeanCoreX31S05
public import EFL13.M33Three.QuadNineLeanCoreX31S06
@[expose] public section
namespace EFL13M33Three.FiveRup.Tape.C31
set_option maxHeartbeats 4800000
set_option maxRecDepth 16384
theorem impossible {v : Model} (h : ∀ c ∈ leaves, holds v c) : False := by
  have stage0 := start h
  have stage1 := part0 stage0
  have stage2 := part1 stage1
  have stage3 := part2 stage2
  have stage4 := part3 stage3
  have stage5 := part4 stage4
  have stage6 := part5 stage5
  have stage7 := part6 stage6
  exact finish (D := db) (k := 19802) (by decide +kernel) stage7
end EFL13M33Three.FiveRup.Tape.C31
