module
public import EFL13.M33Three.QuadNineLeanCoreX17S00
public import EFL13.M33Three.QuadNineLeanCoreX17S01
public import EFL13.M33Three.QuadNineLeanCoreX17S02
public import EFL13.M33Three.QuadNineLeanCoreX17S03
public import EFL13.M33Three.QuadNineLeanCoreX17S04
@[expose] public section
namespace EFL13M33Three.FiveRup.Tape.C17
set_option maxHeartbeats 4800000
set_option maxRecDepth 16384
theorem impossible {v : Model} (h : ∀ c ∈ leaves, holds v c) : False := by
  have stage0 := start h
  have stage1 := part0 stage0
  have stage2 := part1 stage1
  have stage3 := part2 stage2
  have stage4 := part3 stage3
  have stage5 := part4 stage4
  exact finish (D := db) (k := 13404) (by decide +kernel) stage5
end EFL13M33Three.FiveRup.Tape.C17
