module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O55_48_4_3_0_0.D6_49
public import EFL13.Outer.O55_48_4_3_0_0.T7
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k6_49_0 : D6_49_0.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_49_1 : D6_49_1.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_49_2 : D6_49_2.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_49_3 : D6_49_3.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_49 : D6_49.all (EFLTable.fastParent T7 3) = true := by
  simp only [D6_49, EFLTable.Tab.all, k6_49_0, k6_49_1, k6_49_2, k6_49_3, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
