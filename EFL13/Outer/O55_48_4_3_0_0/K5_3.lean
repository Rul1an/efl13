module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O55_48_4_3_0_0.D5_3
public import EFL13.Outer.O55_48_4_3_0_0.T6
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k5_3_0 : D5_3_0.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_3_1 : D5_3_1.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_3_2 : D5_3_2.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_3_3 : D5_3_3.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_3 : D5_3.all (EFLTable.fastParent T6 3) = true := by
  simp only [D5_3, EFLTable.Tab.all, k5_3_0, k5_3_1, k5_3_2, k5_3_3, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
