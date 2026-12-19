module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O55_48_4_3_0_0.D5_5
public import EFL13.Outer.O55_48_4_3_0_0.T6
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k5_5_0 : D5_5_0.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_5_1 : D5_5_1.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_5_2 : D5_5_2.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_5_3 : D5_5_3.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_5 : D5_5.all (EFLTable.fastParent T6 3) = true := by
  simp only [D5_5, EFLTable.Tab.all, k5_5_0, k5_5_1, k5_5_2, k5_5_3, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
