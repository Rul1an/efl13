module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O55_48_4_3_0_0.D6_21
public import EFL13.Outer.O55_48_4_3_0_0.T7
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k6_21_0 : D6_21_0.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_21_1 : D6_21_1.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_21_2 : D6_21_2.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_21_3 : D6_21_3.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_21 : D6_21.all (EFLTable.fastParent T7 3) = true := by
  simp only [D6_21, EFLTable.Tab.all, k6_21_0, k6_21_1, k6_21_2, k6_21_3, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
