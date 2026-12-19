module
public import EFL13.M33Three.QuadNineLeanCoreX01S00
public import EFL13.M33Three.QuadNineLeanCoreX01S01
public import EFL13.M33Three.QuadNineLeanCoreX01S02
public import EFL13.M33Three.QuadNineLeanCoreX01S03
public import EFL13.M33Three.QuadNineLeanCoreX01S04
public import EFL13.M33Three.QuadNineLeanCoreX01S05
public import EFL13.M33Three.QuadNineLeanCoreX01S06
public import EFL13.M33Three.QuadNineLeanCoreX01S07
public import EFL13.M33Three.QuadNineLeanCoreX01S08
public import EFL13.M33Three.QuadNineLeanCoreX01S09
public import EFL13.M33Three.QuadNineLeanCoreX01S10
public import EFL13.M33Three.QuadNineLeanCoreX01S11
public import EFL13.M33Three.QuadNineLeanCoreX01S12
public import EFL13.M33Three.QuadNineLeanCoreX01S13
public import EFL13.M33Three.QuadNineLeanCoreX01S14
public import EFL13.M33Three.QuadNineLeanCoreX01S15
@[expose] public section
namespace EFL13M33Three.FiveRup.Tape.C01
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
  have stage10 := part9 stage9
  have stage11 := part10 stage10
  have stage12 := part11 stage11
  have stage13 := part12 stage12
  have stage14 := part13 stage13
  have stage15 := part14 stage14
  have stage16 := part15 stage15
  exact finish (D := db) (k := 43945) (by decide +kernel) stage16
end EFL13M33Three.FiveRup.Tape.C01
