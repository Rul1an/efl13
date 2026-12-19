module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O59_51_7_1_0_0.D7_3
public import EFL13.Outer.O59_51_7_1_0_0.T8
@[expose] public section
namespace EFLOuter.O59_51_7_1_0_0

theorem k7_3_0 : D7_3_0.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_3_1 : D7_3_1.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_3_2 : D7_3_2.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_3_3 : D7_3_3.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_3_4 : D7_3_4.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_3_5 : D7_3_5.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_3 : D7_3.all (EFLTable.fastParent T8 3) = true := by
  simp only [D7_3, EFLTable.Tab.all, k7_3_0, k7_3_1, k7_3_2, k7_3_3, k7_3_4, k7_3_5, Bool.and_self]

end EFLOuter.O59_51_7_1_0_0
