module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O61_54_6_1_0_0.D5_0
public import EFL13.Outer.O61_54_6_1_0_0.T6
@[expose] public section
namespace EFLOuter.O61_54_6_1_0_0

theorem k5_0_0 : D5_0_0.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_0_1 : D5_0_1.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_0_2 : D5_0_2.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_0_3 : D5_0_3.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_0_4 : D5_0_4.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_0 : D5_0.all (EFLTable.fastParent T6 3) = true := by
  simp only [D5_0, EFLTable.Tab.all, k5_0_0, k5_0_1, k5_0_2, k5_0_3, k5_0_4, Bool.and_self]

end EFLOuter.O61_54_6_1_0_0
