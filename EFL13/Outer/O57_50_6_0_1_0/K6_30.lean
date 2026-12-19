module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O57_50_6_0_1_0.D6_30
public import EFL13.Outer.O57_50_6_0_1_0.T7
@[expose] public section
namespace EFLOuter.O57_50_6_0_1_0

theorem k6_30_0 : D6_30_0.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_30_1 : D6_30_1.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_30_2 : D6_30_2.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_30_3 : D6_30_3.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_30 : D6_30.all (EFLTable.fastParent T7 3) = true := by
  simp only [D6_30, EFLTable.Tab.all, k6_30_0, k6_30_1, k6_30_2, k6_30_3, Bool.and_self]

end EFLOuter.O57_50_6_0_1_0
