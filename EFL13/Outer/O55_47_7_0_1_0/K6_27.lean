module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O55_47_7_0_1_0.D6_27
public import EFL13.Outer.O55_47_7_0_1_0.T7
@[expose] public section
namespace EFLOuter.O55_47_7_0_1_0

theorem k6_27_0 : D6_27_0.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_27_1 : D6_27_1.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_27_2 : D6_27_2.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_27_3 : D6_27_3.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_27 : D6_27.all (EFLTable.fastParent T7 3) = true := by
  simp only [D6_27, EFLTable.Tab.all, k6_27_0, k6_27_1, k6_27_2, k6_27_3, Bool.and_self]

end EFLOuter.O55_47_7_0_1_0
