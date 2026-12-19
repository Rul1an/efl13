module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O62_54_8_0_0_0.D6_10
public import EFL13.Outer.O62_54_8_0_0_0.T7
@[expose] public section
namespace EFLOuter.O62_54_8_0_0_0

theorem k6_10_0 : D6_10_0.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_10_1 : D6_10_1.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_10_2 : D6_10_2.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_10_3 : D6_10_3.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_10 : D6_10.all (EFLTable.fastParent T7 3) = true := by
  simp only [D6_10, EFLTable.Tab.all, k6_10_0, k6_10_1, k6_10_2, k6_10_3, Bool.and_self]

end EFLOuter.O62_54_8_0_0_0
