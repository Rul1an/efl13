module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O55_47_7_0_1_0.D6_16
public import EFL13.Outer.O55_47_7_0_1_0.T7
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k6_16_0 : D6_16_0.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_16_1 : D6_16_1.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_16_2 : D6_16_2.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_16_3 : D6_16_3.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_16 : D6_16.all (EFLTable.fastParent T7 3) = true := by
  simp only [D6_16, EFLTable.Tab.all, k6_16_0, k6_16_1, k6_16_2, k6_16_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
