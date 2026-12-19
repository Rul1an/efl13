module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.QuadNineStage9Y
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk8
open EFLOuter (zipOK gen)
open LL
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def lev10 : Layer := [[7, 73, 112, 152, 162, 196, 276, 296, 322, 385], [38, 82, 104, 140, 176, 193, 280, 289, 324, 386], [67, 88, 100, 133, 138, 176, 268, 273, 290, 448], [67, 88, 100, 133, 138, 176, 268, 274, 289, 448]]
def cert10_0 : List ℕ := []
theorem hit10_0 : zipOK (hit lev10 [7, 88, 98, 148, 168, 268, 274, 289, 448]) (gen [7, 88, 98, 148, 168, 268, 274, 289, 448] 9 3 511) cert10_0 = true := by decide +kernel
def cert10_1 : List ℕ := [3582863701524498]
theorem hit10_1 : zipOK (hit lev10 [7, 88, 100, 146, 168, 265, 304, 322, 388]) (gen [7, 88, 100, 146, 168, 265, 304, 322, 388] 9 3 511) cert10_1 = true := by decide +kernel
def cert10_2 : List ℕ := []
theorem hit10_2 : zipOK (hit lev10 [14, 25, 82, 104, 148, 161, 292, 321, 386]) (gen [14, 25, 82, 104, 148, 161, 292, 321, 386] 9 3 511) cert10_2 = true := by decide +kernel
def cert10_3 : List ℕ := [3582849707939958, 3582841727247393, 3582863653340193]
theorem hit10_3 : zipOK (hit lev10 [25, 50, 84, 138, 164, 193, 268, 289, 322]) (gen [25, 50, 84, 138, 164, 193, 268, 289, 322] 9 3 511) cert10_3 = true := by decide +kernel
def cert10_4 : List ℕ := [3582849659709543]
theorem hit10_4 : zipOK (hit lev10 [25, 82, 100, 140, 162, 193, 266, 276, 289]) (gen [25, 82, 100, 140, 162, 193, 266, 276, 289] 9 3 511) cert10_4 = true := by decide +kernel
def cert10_5 : List ℕ := [3582863632258608]
theorem hit10_5 : zipOK (hit lev10 [28, 97, 146, 168, 196, 266, 292, 336, 385]) (gen [28, 97, 146, 168, 196, 266, 292, 336, 385] 9 3 511) cert10_5 = true := by decide +kernel
def cert10_6 : List ℕ := [3582859053119568, 3582859093021248, 3582859172532528]
theorem hit10_6 : zipOK (hit lev10 [28, 98, 138, 164, 208, 274, 296, 324, 385]) (gen [28, 98, 138, 164, 208, 274, 296, 324, 385] 9 3 511) cert10_6 = true := by decide +kernel
def cert10_7 : List ℕ := [3582859638027858, 3582859610968368, 3582859673944323]
theorem hit10_7 : zipOK (hit lev10 [52, 76, 137, 146, 224, 280, 289, 322, 388]) (gen [52, 76, 137, 146, 224, 280, 289, 322, 388] 9 3 511) cert10_7 = true := by decide +kernel
def cert10_8 : List ℕ := [3582859035301938]
theorem hit10_8 : zipOK (hit lev10 [52, 76, 137, 146, 224, 280, 290, 321, 388]) (gen [52, 76, 137, 146, 224, 280, 290, 321, 388] 9 3 511) cert10_8 = true := by decide +kernel
def cert10_9 : List ℕ := [3582863618541138, 3582863699226708]
theorem hit10_9 : zipOK (hit lev10 [52, 76, 137, 162, 208, 266, 273, 352, 388]) (gen [52, 76, 137, 162, 208, 266, 273, 352, 388] 9 3 511) cert10_9 = true := by decide +kernel
def cert10_10 : List ℕ := []
theorem hit10_10 : zipOK (hit lev10 [84, 104, 131, 152, 164, 262, 265, 304, 448]) (gen [84, 104, 131, 152, 164, 262, 265, 304, 448] 9 3 511) cert10_10 = true := by decide +kernel
def cert10_11 : List ℕ := [3582863701463568, 3582859675914753, 3582863702568993, 3582859173642768]
theorem hit10_11 : zipOK (hit lev10 [88, 97, 138, 176, 196, 276, 296, 322, 385]) (gen [88, 97, 138, 176, 196, 276, 296, 322, 385] 9 3 511) cert10_11 = true := by decide +kernel
theorem route10 : Route lev9 lev10 := by
  intro r0 mem
  simp only [lev9, List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,hit10_0⟩
  · exact ⟨_,hit10_1⟩
  · exact ⟨_,hit10_2⟩
  · exact ⟨_,hit10_3⟩
  · exact ⟨_,hit10_4⟩
  · exact ⟨_,hit10_5⟩
  · exact ⟨_,hit10_6⟩
  · exact ⟨_,hit10_7⟩
  · exact ⟨_,hit10_8⟩
  · exact ⟨_,hit10_9⟩
  · exact ⟨_,hit10_10⟩
  · exact ⟨_,hit10_11⟩
theorem stage10 {F : Finset Line} {L : Line} (S : Quad F L) : Stage F L 10 lev10 :=
  step S (stage9 S) route10
end EFL13M33Three.QuadNine.Walk8
