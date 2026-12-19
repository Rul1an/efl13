module
public import EFL13.M33Three.QuadNineLeanCoreX16S00
public import EFL13.M33Three.QuadNineLeanCoreX16S01
public import EFL13.M33Three.QuadNineLeanCoreX16S02
public import EFL13.M33Three.QuadNineLeanCoreX16S03
@[expose] public section
namespace EFL13M33Three.FiveRup.Tape.C16
set_option maxHeartbeats 4800000
set_option maxRecDepth 16384
theorem impossible {v : Model} (h : ∀ c ∈ leaves, holds v c) : False := by
  have stage0 := start h
  have stage1 := part0 stage0
  have stage2 := part1 stage1
  have stage3 := part2 stage2
  have stage4 := part3 stage3
  exact finish (D := db) (k := 12095) (by decide +kernel) stage4
end EFL13M33Three.FiveRup.Tape.C16
