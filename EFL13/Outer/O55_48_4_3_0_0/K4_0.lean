module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O55_48_4_3_0_0.D4_0
public import EFL13.Outer.O55_48_4_3_0_0.T5
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k4_0_0 : D4_0_0.all (EFLTable.fastParent T5 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k4_0_1 : D4_0_1.all (EFLTable.fastParent T5 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k4_0_2 : D4_0_2.all (EFLTable.fastParent T5 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k4_0_3 : D4_0_3.all (EFLTable.fastParent T5 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k4_0_4 : D4_0_4.all (EFLTable.fastParent T5 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k4_0_5 : D4_0_5.all (EFLTable.fastParent T5 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k4_0_6 : D4_0_6.all (EFLTable.fastParent T5 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k4_0_7 : D4_0_7.all (EFLTable.fastParent T5 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k4_0 : D4_0.all (EFLTable.fastParent T5 3) = true := by
  simp only [D4_0, EFLTable.Tab.all, k4_0_0, k4_0_1, k4_0_2, k4_0_3, k4_0_4, k4_0_5, k4_0_6, k4_0_7, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
