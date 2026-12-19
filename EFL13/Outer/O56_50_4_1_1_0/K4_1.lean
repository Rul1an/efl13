module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O56_50_4_1_1_0.D4_1
public import EFL13.Outer.O56_50_4_1_1_0.T5
@[expose] public section
namespace EFLOuter.O56_50_4_1_1_0

theorem k4_1_0 : D4_1_0.all (EFLTable.fastParent T5 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k4_1_1 : D4_1_1.all (EFLTable.fastParent T5 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k4_1_2 : D4_1_2.all (EFLTable.fastParent T5 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k4_1_3 : D4_1_3.all (EFLTable.fastParent T5 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k4_1_4 : D4_1_4.all (EFLTable.fastParent T5 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k4_1_5 : D4_1_5.all (EFLTable.fastParent T5 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k4_1_6 : D4_1_6.all (EFLTable.fastParent T5 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k4_1_7 : D4_1_7.all (EFLTable.fastParent T5 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k4_1 : D4_1.all (EFLTable.fastParent T5 3) = true := by
  simp only [D4_1, EFLTable.Tab.all, k4_1_0, k4_1_1, k4_1_2, k4_1_3, k4_1_4, k4_1_5, k4_1_6, k4_1_7, Bool.and_self]

end EFLOuter.O56_50_4_1_1_0
