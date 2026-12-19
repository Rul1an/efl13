module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O61_54_6_1_0_0.D5_7
public import EFL13.Outer.O61_54_6_1_0_0.T6
@[expose] public section
namespace EFLOuter.O61_54_6_1_0_0

theorem k5_7_0 : D5_7_0.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_7_1 : D5_7_1.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_7_2 : D5_7_2.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_7_3 : D5_7_3.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_7 : D5_7.all (EFLTable.fastParent T6 3) = true := by
  simp only [D5_7, EFLTable.Tab.all, k5_7_0, k5_7_1, k5_7_2, k5_7_3, Bool.and_self]

end EFLOuter.O61_54_6_1_0_0
