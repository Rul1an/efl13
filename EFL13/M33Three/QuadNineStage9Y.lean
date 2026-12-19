module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.QuadNineStage8Y
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk8
open EFLOuter (zipOK gen)
open LL
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def lev9 : Layer := [[7, 88, 98, 148, 168, 268, 274, 289, 448], [7, 88, 100, 146, 168, 265, 304, 322, 388], [14, 25, 82, 104, 148, 161, 292, 321, 386], [25, 50, 84, 138, 164, 193, 268, 289, 322], [25, 82, 100, 140, 162, 193, 266, 276, 289], [28, 97, 146, 168, 196, 266, 292, 336, 385], [28, 98, 138, 164, 208, 274, 296, 324, 385], [52, 76, 137, 146, 224, 280, 289, 322, 388], [52, 76, 137, 146, 224, 280, 290, 321, 388], [52, 76, 137, 162, 208, 266, 273, 352, 388], [84, 104, 131, 152, 164, 262, 265, 304, 448], [88, 97, 138, 176, 196, 276, 296, 322, 385]]
def cert9_0 : List ℕ := []
theorem hit9_0 : zipOK (hit lev9 [7, 25, 112, 168, 194, 292, 328, 400]) (gen [7, 25, 112, 168, 194, 292, 328, 400] 9 3 511) cert9_0 = true := by decide +kernel
def cert9_1 : List ℕ := [3582845469926928, 3582841459123713]
theorem hit9_1 : zipOK (hit lev9 [11, 28, 104, 161, 208, 304, 322, 388]) (gen [11, 28, 104, 161, 208, 304, 322, 388] 9 3 511) cert9_1 = true := by decide +kernel
def cert9_2 : List ℕ := [3582850581865473]
theorem hit9_2 : zipOK (hit lev9 [11, 28, 104, 164, 208, 304, 322, 385]) (gen [11, 28, 104, 164, 208, 304, 322, 385] 9 3 511) cert9_2 = true := by decide +kernel
def cert9_3 : List ℕ := [3582840920110608]
theorem hit9_3 : zipOK (hit lev9 [11, 112, 148, 168, 194, 280, 292, 321]) (gen [11, 112, 148, 168, 194, 280, 292, 321] 9 3 511) cert9_3 = true := by decide +kernel
def cert9_4 : List ℕ := [3582846022587168]
theorem hit9_4 : zipOK (hit lev9 [11, 112, 152, 164, 193, 276, 290, 328]) (gen [11, 112, 152, 164, 193, 276, 290, 328] 9 3 511) cert9_4 = true := by decide +kernel
def cert9_5 : List ℕ := []
theorem hit9_5 : zipOK (hit lev9 [13, 19, 100, 176, 200, 296, 336, 386]) (gen [13, 19, 100, 176, 200, 296, 336, 386] 9 3 511) cert9_5 = true := by decide +kernel
def cert9_6 : List ℕ := [3582862613902338, 3582862645351968, 3582862912983558]
theorem hit9_6 : zipOK (hit lev9 [19, 112, 164, 200, 276, 296, 322, 385]) (gen [19, 112, 164, 200, 276, 296, 322, 385] 9 3 511) cert9_6 = true := by decide +kernel
def cert9_7 : List ℕ := [3582862598234448, 3582863383941153]
theorem hit9_7 : zipOK (hit lev9 [21, 112, 162, 200, 259, 296, 324, 400]) (gen [21, 112, 162, 200, 259, 296, 324, 400] 9 3 511) cert9_7 = true := by decide +kernel
def cert9_8 : List ℕ := [3582859106396208, 3582863668040208]
theorem hit9_8 : zipOK (hit lev9 [25, 100, 148, 168, 194, 268, 290, 336]) (gen [25, 100, 148, 168, 194, 268, 290, 336] 9 3 511) cert9_8 = true := by decide +kernel
def cert9_9 : List ℕ := [3582862279664688, 3582862844581728]
theorem hit9_9 : zipOK (hit lev9 [26, 49, 76, 164, 194, 265, 352, 400]) (gen [26, 49, 76, 164, 194, 265, 352, 400] 9 3 511) cert9_9 = true := by decide +kernel
def cert9_10 : List ℕ := [3582850513442928, 3582846241567248, 3582851054776848, 3582862645678608]
theorem hit9_10 : zipOK (hit lev9 [26, 76, 112, 164, 194, 276, 290, 392]) (gen [26, 76, 112, 164, 194, 276, 290, 392] 9 3 511) cert9_10 = true := by decide +kernel
def cert9_11 : List ℕ := [3582858824540673, 3582858903306753]
theorem hit9_11 : zipOK (hit lev9 [28, 98, 176, 200, 259, 296, 336, 388]) (gen [28, 98, 176, 200, 259, 296, 336, 388] 9 3 511) cert9_11 = true := by decide +kernel
def cert9_12 : List ℕ := [3582862833354003, 3582862912016433]
theorem hit9_12 : zipOK (hit lev9 [28, 112, 162, 193, 259, 296, 324, 400]) (gen [28, 112, 162, 193, 259, 296, 324, 400] 9 3 511) cert9_12 = true := by decide +kernel
def cert9_13 : List ℕ := [3582863420298288, 3582850514841858, 3582846810009633, 3582862900408833]
theorem hit9_13 : zipOK (hit lev9 [42, 76, 112, 148, 161, 274, 321, 392]) (gen [42, 76, 112, 148, 161, 274, 321, 392] 9 3 511) cert9_13 = true := by decide +kernel
def cert9_14 : List ℕ := [3582837896132613, 3582862900408353]
theorem hit9_14 : zipOK (hit lev9 [44, 74, 112, 146, 161, 273, 324, 392]) (gen [44, 74, 112, 146, 161, 273, 324, 392] 9 3 511) cert9_14 = true := by decide +kernel
def cert9_15 : List ℕ := [3582849393853488, 3582855398830338, 3582863700211008]
theorem hit9_15 : zipOK (hit lev9 [49, 74, 100, 140, 146, 265, 336, 416]) (gen [49, 74, 100, 140, 146, 265, 336, 416] 9 3 511) cert9_15 = true := by decide +kernel
def cert9_16 : List ℕ := [3582858066673968, 3582859076244528, 3582858902257923, 3582859661153283]
theorem hit9_16 : zipOK (hit lev9 [49, 84, 168, 194, 259, 268, 352, 400]) (gen [49, 84, 168, 194, 259, 268, 352, 400] 9 3 511) cert9_16 = true := by decide +kernel
def cert9_17 : List ℕ := [3582858066673713, 3582859661149203]
theorem hit9_17 : zipOK (hit lev9 [49, 84, 168, 194, 262, 265, 352, 400]) (gen [49, 84, 168, 194, 262, 265, 352, 400] 9 3 511) cert9_17 = true := by decide +kernel
def cert9_18 : List ℕ := [3582863084749668, 3582862374023238, 3582862026032643, 3582863683445808]
theorem hit9_18 : zipOK (hit lev9 [49, 88, 164, 194, 276, 290, 321, 392]) (gen [49, 88, 164, 194, 276, 290, 321, 392] 9 3 511) cert9_18 = true := by decide +kernel
def cert9_19 : List ℕ := []
theorem hit9_19 : zipOK (hit lev9 [52, 104, 152, 196, 259, 268, 336, 416]) (gen [52, 104, 152, 196, 259, 268, 336, 416] 9 3 511) cert9_19 = true := by decide +kernel
def cert9_20 : List ℕ := [3582862896353808, 3582862831345968, 3582863370170433, 3582862915941633]
theorem hit9_20 : zipOK (hit lev9 [56, 74, 148, 224, 265, 292, 336, 386]) (gen [56, 74, 148, 224, 265, 292, 336, 386] 9 3 511) cert9_20 = true := by decide +kernel
def cert9_21 : List ℕ := [3582863100821808, 3582862346830608, 3582863451767568, 3582863700476208]
theorem hit9_21 : zipOK (hit lev9 [56, 98, 148, 200, 262, 265, 336, 416]) (gen [56, 98, 148, 200, 262, 265, 336, 416] 9 3 511) cert9_21 = true := by decide +kernel
def cert9_22 : List ℕ := [3582842145899088, 3582858252272208]
theorem hit9_22 : zipOK (hit lev9 [69, 88, 98, 148, 168, 268, 304, 386]) (gen [69, 88, 98, 148, 168, 268, 304, 386] 9 3 511) cert9_22 = true := by decide +kernel
def cert9_23 : List ℕ := []
theorem hit9_23 : zipOK (hit lev9 [76, 112, 148, 168, 194, 259, 280, 292]) (gen [76, 112, 148, 168, 194, 259, 280, 292] 9 3 511) cert9_23 = true := by decide +kernel
def cert9_24 : List ℕ := [3582862563759888, 3582862561801488, 3582862562911248, 3582862564869648]
theorem hit9_24 : zipOK (hit lev9 [76, 112, 148, 168, 280, 292, 322, 385]) (gen [76, 112, 148, 168, 280, 292, 322, 385] 9 3 511) cert9_24 = true := by decide +kernel
def cert9_25 : List ℕ := [3582863366779653, 3582862360131408, 3582858269050128]
theorem hit9_25 : zipOK (hit lev9 [82, 104, 145, 164, 259, 304, 324, 392]) (gen [82, 104, 145, 164, 259, 304, 324, 392] 9 3 511) cert9_25 = true := by decide +kernel
def cert9_26 : List ℕ := [3582863084766723, 3582862073226288, 3582863113412868, 3582862614992448]
theorem hit9_26 : zipOK (hit lev9 [82, 104, 148, 161, 259, 304, 324, 392]) (gen [82, 104, 148, 161, 259, 304, 324, 392] 9 3 511) cert9_26 = true := by decide +kernel
def cert9_27 : List ℕ := [3582863703552528, 3582863130129168, 3582862895305488, 3582863403536688, 3582863703490578]
theorem hit9_27 : zipOK (hit lev9 [88, 100, 146, 168, 265, 304, 322, 388]) (gen [88, 100, 146, 168, 265, 304, 322, 388] 9 3 511) cert9_27 = true := by decide +kernel
def cert9_28 : List ℕ := [3582859626480198, 3582863684476998, 3582863685477138, 3582863687627808, 3582863685652578]
theorem hit9_28 : zipOK (hit lev9 [97, 148, 162, 200, 280, 292, 322, 385]) (gen [97, 148, 162, 200, 280, 292, 322, 385] 9 3 511) cert9_28 = true := by decide +kernel
def cert9_29 : List ℕ := [3582863654080578, 3582859643282178, 3582859659317298, 3582863701513218, 3582863687750688, 3582863703355968]
theorem hit9_29 : zipOK (hit lev9 [97, 152, 162, 196, 262, 296, 336, 385]) (gen [97, 152, 162, 196, 262, 296, 336, 385] 9 3 511) cert9_29 = true := by decide +kernel
def cert9_30 : List ℕ := [3582863666779728, 3582863652049248, 3582863634359568, 3582863635338768, 3582863652295968, 3582863670989328, 3582863701451088]
theorem hit9_30 : zipOK (hit lev9 [112, 146, 164, 200, 280, 290, 324, 385]) (gen [112, 146, 164, 200, 280, 290, 324, 385] 9 3 511) cert9_30 = true := by decide +kernel
theorem route9 : Route lev8 lev9 := by
  intro r0 mem
  simp only [lev8, List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,hit9_0⟩
  · exact ⟨_,hit9_1⟩
  · exact ⟨_,hit9_2⟩
  · exact ⟨_,hit9_3⟩
  · exact ⟨_,hit9_4⟩
  · exact ⟨_,hit9_5⟩
  · exact ⟨_,hit9_6⟩
  · exact ⟨_,hit9_7⟩
  · exact ⟨_,hit9_8⟩
  · exact ⟨_,hit9_9⟩
  · exact ⟨_,hit9_10⟩
  · exact ⟨_,hit9_11⟩
  · exact ⟨_,hit9_12⟩
  · exact ⟨_,hit9_13⟩
  · exact ⟨_,hit9_14⟩
  · exact ⟨_,hit9_15⟩
  · exact ⟨_,hit9_16⟩
  · exact ⟨_,hit9_17⟩
  · exact ⟨_,hit9_18⟩
  · exact ⟨_,hit9_19⟩
  · exact ⟨_,hit9_20⟩
  · exact ⟨_,hit9_21⟩
  · exact ⟨_,hit9_22⟩
  · exact ⟨_,hit9_23⟩
  · exact ⟨_,hit9_24⟩
  · exact ⟨_,hit9_25⟩
  · exact ⟨_,hit9_26⟩
  · exact ⟨_,hit9_27⟩
  · exact ⟨_,hit9_28⟩
  · exact ⟨_,hit9_29⟩
  · exact ⟨_,hit9_30⟩
theorem stage9 {F : Finset Line} {L : Line} (S : Quad F L) : Stage F L 9 lev9 :=
  step S (stage8 S) route9
end EFL13M33Three.QuadNine.Walk8
