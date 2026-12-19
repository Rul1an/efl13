module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O55_48_4_3_0_0.D6_46
public import EFL13.Outer.O55_48_4_3_0_0.T7
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k6_46_0 : D6_46_0.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_46_1 : D6_46_1.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_46_2 : D6_46_2.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_46_3 : D6_46_3.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_46 : D6_46.all (EFLTable.fastParent T7 3) = true := by
  simp only [D6_46, EFLTable.Tab.all, k6_46_0, k6_46_1, k6_46_2, k6_46_3, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
