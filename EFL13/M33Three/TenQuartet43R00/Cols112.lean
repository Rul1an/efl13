module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Cols000

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem column112 : cols[112]! = planes plans 112 := by
  rw [planes_of_ink rowPin43 (by decide : 112<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column113 : cols[113]! = planes plans 113 := by
  rw [planes_of_ink rowPin43 (by decide : 113<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column114 : cols[114]! = planes plans 114 := by
  rw [planes_of_ink rowPin43 (by decide : 114<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column115 : cols[115]! = planes plans 115 := by
  rw [planes_of_ink rowPin43 (by decide : 115<120)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R00
