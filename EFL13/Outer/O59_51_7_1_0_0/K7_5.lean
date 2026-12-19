module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O59_51_7_1_0_0.D7_5
public import EFL13.Outer.O59_51_7_1_0_0.T8
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k7_5_0 : D7_5_0.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_5_1 : D7_5_1.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_5_2 : D7_5_2.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_5_3 : D7_5_3.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_5_4 : D7_5_4.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_5_5 : D7_5_5.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_5 : D7_5.all (EFLTable.fastParent T8 3) = true := by
  simp only [D7_5, EFLTable.Tab.all, k7_5_0, k7_5_1, k7_5_2, k7_5_3, k7_5_4, k7_5_5, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
