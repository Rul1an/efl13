module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O55_48_4_3_0_0.D6_50
public import EFL13.Outer.O55_48_4_3_0_0.T7
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k6_50_0 : D6_50_0.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_50_1 : D6_50_1.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_50_2 : D6_50_2.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_50_3 : D6_50_3.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_50 : D6_50.all (EFLTable.fastParent T7 3) = true := by
  simp only [D6_50, EFLTable.Tab.all, k6_50_0, k6_50_1, k6_50_2, k6_50_3, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
