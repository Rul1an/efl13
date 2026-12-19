module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O55_48_4_3_0_0.D6_34
public import EFL13.Outer.O55_48_4_3_0_0.T7
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k6_34_0 : D6_34_0.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_34_1 : D6_34_1.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_34_2 : D6_34_2.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_34_3 : D6_34_3.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_34 : D6_34.all (EFLTable.fastParent T7 3) = true := by
  simp only [D6_34, EFLTable.Tab.all, k6_34_0, k6_34_1, k6_34_2, k6_34_3, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
