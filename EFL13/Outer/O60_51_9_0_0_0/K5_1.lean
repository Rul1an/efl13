module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O60_51_9_0_0_0.D5_1
public import EFL13.Outer.O60_51_9_0_0_0.T6
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k5_1_0 : D5_1_0.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_1_1 : D5_1_1.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_1_2 : D5_1_2.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_1_3 : D5_1_3.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_1 : D5_1.all (EFLTable.fastParent T6 3) = true := by
  simp only [D5_1, EFLTable.Tab.all, k5_1_0, k5_1_1, k5_1_2, k5_1_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
