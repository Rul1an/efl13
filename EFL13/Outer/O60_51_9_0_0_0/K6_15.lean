module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O60_51_9_0_0_0.D6_15
public import EFL13.Outer.O60_51_9_0_0_0.T7
@[expose] public section
namespace EFLOuter.O60_51_9_0_0_0

theorem k6_15_0 : D6_15_0.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_15_1 : D6_15_1.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_15_2 : D6_15_2.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_15_3 : D6_15_3.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_15 : D6_15.all (EFLTable.fastParent T7 3) = true := by
  simp only [D6_15, EFLTable.Tab.all, k6_15_0, k6_15_1, k6_15_2, k6_15_3, Bool.and_self]

end EFLOuter.O60_51_9_0_0_0
