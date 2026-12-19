module
public import EFL13.M33Three.ReciprocalTwoBatchFiveBanks
public import EFL13.M33Three.QuadNineLeanCoreFinishX00
public import EFL13.M33Three.QuadNineLeanCoreFinishX01
public import EFL13.M33Three.QuadNineLeanCoreFinishX02
public import EFL13.M33Three.QuadNineLeanCoreFinishX03
public import EFL13.M33Three.QuadNineLeanCoreFinishX04
public import EFL13.M33Three.QuadNineLeanCoreFinishX09
public import EFL13.M33Three.QuadNineLeanCoreFinishX10
public import EFL13.M33Three.QuadNineLeanCoreFinishX11
public import EFL13.M33Three.QuadNineLeanCoreFinishX12
public import EFL13.M33Three.QuadNineLeanCoreFinishX14
public import EFL13.M33Three.QuadNineLeanCoreFinishX16
public import EFL13.M33Three.QuadNineLeanCoreFinishX17
public import EFL13.M33Three.QuadNineLeanCoreFinishX18
public import EFL13.M33Three.QuadNineLeanCoreFinishX21
public import EFL13.M33Three.QuadNineLeanCoreFinishX22
public import EFL13.M33Three.QuadNineLeanCoreFinishX23
public import EFL13.M33Three.QuadNineLeanCoreFinishX24
public import EFL13.M33Three.QuadNineLeanCoreFinishX26
public import EFL13.M33Three.QuadNineLeanCoreFinishX28
public import EFL13.M33Three.QuadNineLeanCoreFinishX29
public import EFL13.M33Three.QuadNineLeanCoreFinishX32
public import EFL13.M33Three.QuadNineLeanCoreFinishX33
@[expose] public section
namespace EFL13M33Three.QuadNine
open Walk8 Mono39
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
def fromCore : Layer := [[7, 152, 224, 296, 336, 388], [7, 176, 200, 280, 292, 322], [14, 98, 152, 193, 276, 289], [14, 164, 208, 304, 328, 385], [14, 164, 208, 304, 328, 386], [28, 162, 196, 296, 336, 385], [28, 168, 193, 290, 336, 388], [28, 176, 194, 296, 321, 388], [28, 176, 200, 290, 321, 388], [56, 196, 259, 268, 336, 416], [70, 176, 200, 296, 336, 388], [73, 146, 224, 292, 336, 392], [84, 168, 194, 268, 352, 400], [88, 164, 276, 296, 321, 386], [88, 176, 196, 296, 322, 385], [98, 133, 152, 268, 336, 416], [98, 161, 208, 304, 328, 388], [104, 152, 193, 262, 336, 416], [112, 146, 200, 296, 321, 388], [134, 176, 200, 280, 292, 322], [176, 200, 259, 296, 336, 388], [176, 200, 280, 292, 322, 385]]
def leftCore : Layer := [[14, 176, 193, 276, 296, 322], [28, 131, 224, 296, 336, 388], [28, 134, 224, 296, 336, 385], [28, 161, 208, 266, 352, 388], [38, 88, 97, 138, 276, 385], [70, 176, 200, 259, 280, 292], [88, 161, 194, 276, 352, 392], [88, 164, 194, 259, 276, 296], [100, 168, 208, 304, 328, 388], [104, 176, 194, 292, 336, 392], [148, 168, 194, 268, 289, 336], [148, 168, 194, 280, 292, 321]]
theorem bankSizes : fromCore.Nodup ∧ fromCore.length = 22 ∧ leftCore.Nodup ∧
    leftCore.length = 12 ∧ lev6.filter (fun r => decide (r ∉ fromCore)) = leftCore ∧
    (fromCore.all fun r => decide (r ∈ lev6)) = true ∧
    c2.length + c3.length + lev4.length + lev5.length + leftCore.length = 47 := by
  decide +kernel

theorem solvedCore : ∀ t ∈ fromCore, UniversalShort t := by
  intro t h
  simp only [fromCore,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ShortPack.C00.solved
  · exact ShortPack.C01.solved
  · exact ShortPack.C02.solved
  · exact ShortPack.C03.solved
  · exact ShortPack.C04.solved
  · exact ShortPack.C09.solved
  · exact ShortPack.C10.solved
  · exact ShortPack.C11.solved
  · exact ShortPack.C12.solved
  · exact ShortPack.C14.solved
  · exact ShortPack.C16.solved
  · exact ShortPack.C17.solved
  · exact ShortPack.C18.solved
  · exact ShortPack.C21.solved
  · exact ShortPack.C22.solved
  · exact ShortPack.C23.solved
  · exact ShortPack.C24.solved
  · exact ShortPack.C26.solved
  · exact ShortPack.C28.solved
  · exact ShortPack.C29.solved
  · exact ShortPack.C32.solved
  · exact ShortPack.C33.solved

theorem reuseCore (rest : MaxBank 6 leftCore) : MaxBank 6 lev6 := by
  intro t mem
  by_cases known : t ∈ fromCore
  · intro T ls tri U valid _ _ _
    obtain ⟨c,W,work,fits,G,ready⟩ :=
      solvedCore t known T ls tri U valid.rows valid.sub valid.apart
    exact ofShort work fits G ready
  apply rest t
  rw [← bankSizes.2.2.2.2.1]
  exact List.mem_filter.mpr ⟨mem,decide_eq_true known⟩

end EFL13M33Three.QuadNine
