module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O60_51_9_0_0_0.D7_29
public import EFL13.Outer.O60_51_9_0_0_0.T8
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k7_29_0 : D7_29_0.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_29_1 : D7_29_1.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_29_2 : D7_29_2.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_29_3 : D7_29_3.all (EFLTable.fastParent T8 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k7_29 : D7_29.all (EFLTable.fastParent T8 3) = true := by
  simp only [D7_29, EFLTable.Tab.all, k7_29_0, k7_29_1, k7_29_2, k7_29_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
