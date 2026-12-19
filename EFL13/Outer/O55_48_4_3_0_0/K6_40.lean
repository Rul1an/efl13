module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O55_48_4_3_0_0.D6_40
public import EFL13.Outer.O55_48_4_3_0_0.T7
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k6_40_0 : D6_40_0.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_40_1 : D6_40_1.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_40_2 : D6_40_2.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_40_3 : D6_40_3.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_40 : D6_40.all (EFLTable.fastParent T7 3) = true := by
  simp only [D6_40, EFLTable.Tab.all, k6_40_0, k6_40_1, k6_40_2, k6_40_3, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
