module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O56_50_4_1_1_0.D5_4
public import EFL13.Outer.O56_50_4_1_1_0.T6
@[expose] public section
namespace EFLOuter.O56_50_4_1_1_0

theorem k5_4_0 : D5_4_0.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_4_1 : D5_4_1.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_4_2 : D5_4_2.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_4_3 : D5_4_3.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_4_4 : D5_4_4.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_4_5 : D5_4_5.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_4_6 : D5_4_6.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_4_7 : D5_4_7.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_4 : D5_4.all (EFLTable.fastParent T6 3) = true := by
  simp only [D5_4, EFLTable.Tab.all, k5_4_0, k5_4_1, k5_4_2, k5_4_3, k5_4_4, k5_4_5, k5_4_6, k5_4_7, Bool.and_self]

end EFLOuter.O56_50_4_1_1_0
