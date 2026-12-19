module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O62_54_8_0_0_0.D7_9
public import EFL13.Outer.O62_54_8_0_0_0.T8
@[expose] public section
namespace EFLOuter.O62_54_8_0_0_0

theorem k7_9_0 : D7_9_0.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_9_1 : D7_9_1.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_9_2 : D7_9_2.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_9_3 : D7_9_3.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_9 : D7_9.all (EFLTable.fastParent T8 3) = true := by
  simp only [D7_9, EFLTable.Tab.all, k7_9_0, k7_9_1, k7_9_2, k7_9_3, Bool.and_self]

end EFLOuter.O62_54_8_0_0_0
