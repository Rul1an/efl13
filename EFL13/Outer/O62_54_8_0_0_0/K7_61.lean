module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O62_54_8_0_0_0.D7_61
public import EFL13.Outer.O62_54_8_0_0_0.T8
@[expose] public section
namespace EFLOuter.O62_54_8_0_0_0

theorem k7_61_0 : D7_61_0.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_61_1 : D7_61_1.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_61_2 : D7_61_2.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_61_3 : D7_61_3.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_61 : D7_61.all (EFLTable.fastParent T8 3) = true := by
  simp only [D7_61, EFLTable.Tab.all, k7_61_0, k7_61_1, k7_61_2, k7_61_3, Bool.and_self]

end EFLOuter.O62_54_8_0_0_0
