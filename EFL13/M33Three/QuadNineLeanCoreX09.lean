module
public import EFL13.M33Three.QuadNineLeanCoreX09S00
public import EFL13.M33Three.QuadNineLeanCoreX09S01
public import EFL13.M33Three.QuadNineLeanCoreX09S02
public import EFL13.M33Three.QuadNineLeanCoreX09S03
public import EFL13.M33Three.QuadNineLeanCoreX09S04
public import EFL13.M33Three.QuadNineLeanCoreX09S05
public import EFL13.M33Three.QuadNineLeanCoreX09S06
public import EFL13.M33Three.QuadNineLeanCoreX09S07
public import EFL13.M33Three.QuadNineLeanCoreX09S08
@[expose] public section
namespace EFL13M33Three.FiveRup.Tape.C09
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
  have stage8 := part7 stage7
  have stage9 := part8 stage8
  exact finish (D := db) (k := 24891) (by decide +kernel) stage9
end EFL13M33Three.FiveRup.Tape.C09
