module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O60_51_9_0_0_0.D7_60
public import EFL13.Outer.O60_51_9_0_0_0.T8
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k7_60_0 : D7_60_0.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_60_1 : D7_60_1.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_60_2 : D7_60_2.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_60_3 : D7_60_3.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_60 : D7_60.all (EFLTable.fastParent T8 3) = true := by
  simp only [D7_60, EFLTable.Tab.all, k7_60_0, k7_60_1, k7_60_2, k7_60_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
