module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O62_54_8_0_0_0.D7_4
public import EFL13.Outer.O62_54_8_0_0_0.T8
@[expose] public section
namespace EFLOuter.O62_54_8_0_0_0

theorem k7_4_0 : D7_4_0.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_4_1 : D7_4_1.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_4_2 : D7_4_2.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_4_3 : D7_4_3.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_4 : D7_4.all (EFLTable.fastParent T8 3) = true := by
  simp only [D7_4, EFLTable.Tab.all, k7_4_0, k7_4_1, k7_4_2, k7_4_3, Bool.and_self]

end EFLOuter.O62_54_8_0_0_0
