module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.QuadNineStage11Y
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk8
open EFLOuter (zipOK gen)
open LL
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def lev12 : Layer := [[7, 25, 42, 76, 112, 146, 164, 193, 276, 289, 322, 392]]
def cert12_0 : List ℕ := [3582859644580368]
theorem hit12_0 : zipOK (hit lev12 [26, 44, 73, 112, 145, 162, 196, 276, 289, 322, 392]) (gen [26, 44, 73, 112, 145, 162, 196, 276, 289, 322, 392] 9 3 511) cert12_0 = true := by decide +kernel
theorem route12 : Route lev11 lev12 := by
  intro r0 mem
  simp only [lev11, List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact ⟨_,hit12_0⟩
theorem stage12 {F : Finset Line} {L : Line} (S : Quad F L) : Stage F L 12 lev12 :=
  step S (stage11 S) route12
end EFL13M33Three.QuadNine.Walk8
