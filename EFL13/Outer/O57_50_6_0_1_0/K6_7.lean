module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O57_50_6_0_1_0.D6_7
public import EFL13.Outer.O57_50_6_0_1_0.T7
@[expose] public section
namespace EFLOuter.O57_50_6_0_1_0

theorem k6_7_0 : D6_7_0.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_7_1 : D6_7_1.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_7_2 : D6_7_2.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_7_3 : D6_7_3.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_7 : D6_7.all (EFLTable.fastParent T7 3) = true := by
  simp only [D6_7, EFLTable.Tab.all, k6_7_0, k6_7_1, k6_7_2, k6_7_3, Bool.and_self]

end EFLOuter.O57_50_6_0_1_0
