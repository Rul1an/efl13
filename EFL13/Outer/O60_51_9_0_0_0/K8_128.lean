module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O60_51_9_0_0_0.D8_128
public import EFL13.Outer.O60_51_9_0_0_0.T9
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k8_128_0 : D8_128_0.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_128_1 : D8_128_1.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_128_2 : D8_128_2.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_128_3 : D8_128_3.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_128_4 : D8_128_4.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_128_5 : D8_128_5.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_128_6 : D8_128_6.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_128_7 : D8_128_7.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_128 : D8_128.all (EFLTable.fastParent T9 3) = true := by
  simp only [D8_128, EFLTable.Tab.all, k8_128_0, k8_128_1, k8_128_2, k8_128_3, k8_128_4, k8_128_5, k8_128_6, k8_128_7, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
