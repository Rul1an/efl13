module
public import EFL13.M33Three.QuadNineLeanCoreX29S00
public import EFL13.M33Three.QuadNineLeanCoreX29S01
public import EFL13.M33Three.QuadNineLeanCoreX29S02
@[expose] public section
namespace EFL13M33Three.FiveRup.Tape.C29
set_option maxHeartbeats 4800000
set_option maxRecDepth 16384
theorem impossible {v : Model} (h : ∀ c ∈ leaves, holds v c) : False := by
  have stage0 := start h
  have stage1 := part0 stage0
  have stage2 := part1 stage1
  have stage3 := part2 stage2
  exact finish (D := db) (k := 9988) (by decide +kernel) stage3
end EFL13M33Three.FiveRup.Tape.C29
