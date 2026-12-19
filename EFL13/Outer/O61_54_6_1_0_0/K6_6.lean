module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O61_54_6_1_0_0.D6_6
public import EFL13.Outer.O61_54_6_1_0_0.T7
@[expose] public section
namespace EFLOuter.O61_54_6_1_0_0

theorem k6_6_0 : D6_6_0.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_6_1 : D6_6_1.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_6_2 : D6_6_2.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_6_3 : D6_6_3.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_6_4 : D6_6_4.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_6_5 : D6_6_5.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_6_6 : D6_6_6.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_6_7 : D6_6_7.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_6 : D6_6.all (EFLTable.fastParent T7 3) = true := by
  simp only [D6_6, EFLTable.Tab.all, k6_6_0, k6_6_1, k6_6_2, k6_6_3, k6_6_4, k6_6_5, k6_6_6, k6_6_7, Bool.and_self]

end EFLOuter.O61_54_6_1_0_0
