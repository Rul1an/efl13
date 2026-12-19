module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O60_51_9_0_0_0.D7_26
public import EFL13.Outer.O60_51_9_0_0_0.T8
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k7_26_0 : D7_26_0.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_26_1 : D7_26_1.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_26_2 : D7_26_2.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_26_3 : D7_26_3.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_26 : D7_26.all (EFLTable.fastParent T8 3) = true := by
  simp only [D7_26, EFLTable.Tab.all, k7_26_0, k7_26_1, k7_26_2, k7_26_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
