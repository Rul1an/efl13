module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O60_51_9_0_0_0.D8_192
public import EFL13.Outer.O60_51_9_0_0_0.T9
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k8_192_0 : D8_192_0.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_192_1 : D8_192_1.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_192_2 : D8_192_2.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_192_3 : D8_192_3.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_192_4 : D8_192_4.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_192_5 : D8_192_5.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_192_6 : D8_192_6.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_192_7 : D8_192_7.all (EFLTable.fastParent T9 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k8_192 : D8_192.all (EFLTable.fastParent T9 3) = true := by
  simp only [D8_192, EFLTable.Tab.all, k8_192_0, k8_192_1, k8_192_2, k8_192_3, k8_192_4, k8_192_5, k8_192_6, k8_192_7, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
