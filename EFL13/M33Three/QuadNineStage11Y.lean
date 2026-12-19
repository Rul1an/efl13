module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.QuadNineStage10Y
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk8
open EFLOuter (zipOK gen)
open LL
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def lev11 : Layer := [[26, 44, 73, 112, 145, 162, 196, 276, 289, 322, 392]]
def cert11_0 : List ℕ := []
theorem hit11_0 : zipOK (hit lev11 [7, 73, 112, 152, 162, 196, 276, 296, 322, 385]) (gen [7, 73, 112, 152, 162, 196, 276, 296, 322, 385] 9 3 511) cert11_0 = true := by decide +kernel
def cert11_1 : List ℕ := [3582863687696433, 3582863184503553]
theorem hit11_1 : zipOK (hit lev11 [38, 82, 104, 140, 176, 193, 280, 289, 324, 386]) (gen [38, 82, 104, 140, 176, 193, 280, 289, 324, 386] 9 3 511) cert11_1 = true := by decide +kernel
def cert11_2 : List ℕ := [3582850513700913, 3582854546092563]
theorem hit11_2 : zipOK (hit lev11 [67, 88, 100, 133, 138, 176, 268, 273, 290, 448]) (gen [67, 88, 100, 133, 138, 176, 268, 273, 290, 448] 9 3 511) cert11_2 = true := by decide +kernel
def cert11_3 : List ℕ := []
theorem hit11_3 : zipOK (hit lev11 [67, 88, 100, 133, 138, 176, 268, 274, 289, 448]) (gen [67, 88, 100, 133, 138, 176, 268, 274, 289, 448] 9 3 511) cert11_3 = true := by decide +kernel
theorem route11 : Route lev10 lev11 := by
  intro r0 mem
  simp only [lev10, List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ⟨_,hit11_0⟩
  · exact ⟨_,hit11_1⟩
  · exact ⟨_,hit11_2⟩
  · exact ⟨_,hit11_3⟩
theorem stage11 {F : Finset Line} {L : Line} (S : Quad F L) : Stage F L 11 lev11 :=
  step S (stage10 S) route11
end EFL13M33Three.QuadNine.Walk8
