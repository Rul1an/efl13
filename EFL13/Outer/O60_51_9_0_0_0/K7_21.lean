module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O60_51_9_0_0_0.D7_21
public import EFL13.Outer.O60_51_9_0_0_0.T8
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k7_21_0 : D7_21_0.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_21_1 : D7_21_1.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_21_2 : D7_21_2.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_21_3 : D7_21_3.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_21 : D7_21.all (EFLTable.fastParent T8 3) = true := by
  simp only [D7_21, EFLTable.Tab.all, k7_21_0, k7_21_1, k7_21_2, k7_21_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
