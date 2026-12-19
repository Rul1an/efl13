module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O55_48_4_3_0_0.D5_6
public import EFL13.Outer.O55_48_4_3_0_0.T6
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k5_6_0 : D5_6_0.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_6_1 : D5_6_1.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_6_2 : D5_6_2.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_6_3 : D5_6_3.all (EFLTable.fastParent T6 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k5_6 : D5_6.all (EFLTable.fastParent T6 3) = true := by
  simp only [D5_6, EFLTable.Tab.all, k5_6_0, k5_6_1, k5_6_2, k5_6_3, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
