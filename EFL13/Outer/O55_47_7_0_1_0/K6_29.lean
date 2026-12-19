module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O55_47_7_0_1_0.D6_29
public import EFL13.Outer.O55_47_7_0_1_0.T7
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k6_29_0 : D6_29_0.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_29_1 : D6_29_1.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_29_2 : D6_29_2.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_29_3 : D6_29_3.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_29 : D6_29.all (EFLTable.fastParent T7 3) = true := by
  simp only [D6_29, EFLTable.Tab.all, k6_29_0, k6_29_1, k6_29_2, k6_29_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
