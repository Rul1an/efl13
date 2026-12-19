module
public import EFL13.M33Three.QuadNineLeanCoreX12S00
public import EFL13.M33Three.QuadNineLeanCoreX12S01
public import EFL13.M33Three.QuadNineLeanCoreX12S02
public import EFL13.M33Three.QuadNineLeanCoreX12S03
public import EFL13.M33Three.QuadNineLeanCoreX12S04
public import EFL13.M33Three.QuadNineLeanCoreX12S05
public import EFL13.M33Three.QuadNineLeanCoreX12S06
public import EFL13.M33Three.QuadNineLeanCoreX12S07
@[expose] public section
namespace EFL13M33Three.FiveRup.Tape.C12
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
  exact finish (D := db) (k := 23198) (by decide +kernel) stage8
end EFL13M33Three.FiveRup.Tape.C12
