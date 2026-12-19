module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O60_51_9_0_0_0.D8_1
public import EFL13.Outer.O60_51_9_0_0_0.T9
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k8_1_0 : D8_1_0.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_1_1 : D8_1_1.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_1_2 : D8_1_2.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_1_3 : D8_1_3.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_1_4 : D8_1_4.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_1_5 : D8_1_5.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_1_6 : D8_1_6.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_1_7 : D8_1_7.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_1 : D8_1.all (EFLTable.fastParent T9 3) = true := by
  simp only [D8_1, EFLTable.Tab.all, k8_1_0, k8_1_1, k8_1_2, k8_1_3, k8_1_4, k8_1_5, k8_1_6, k8_1_7, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
