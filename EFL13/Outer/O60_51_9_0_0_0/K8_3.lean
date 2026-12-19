module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O60_51_9_0_0_0.D8_3
public import EFL13.Outer.O60_51_9_0_0_0.T9
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k8_3_0 : D8_3_0.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_3_1 : D8_3_1.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_3_2 : D8_3_2.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_3_3 : D8_3_3.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_3_4 : D8_3_4.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_3_5 : D8_3_5.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_3_6 : D8_3_6.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_3_7 : D8_3_7.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_3 : D8_3.all (EFLTable.fastParent T9 3) = true := by
  simp only [D8_3, EFLTable.Tab.all, k8_3_0, k8_3_1, k8_3_2, k8_3_3, k8_3_4, k8_3_5, k8_3_6, k8_3_7, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
