module
public import EFL13.Outer.Small
public import EFL13.Outer.Lanes
public import EFL13.Outer.O55_48_4_3_0_0.D6_53
public import EFL13.Outer.O55_48_4_3_0_0.T7
@[expose] public section
namespace EFLOuter.O55_48_4_3_0_0

theorem k6_53_0 : D6_53_0.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_53_1 : D6_53_1.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_53_2 : D6_53_2.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_53_3 : D6_53_3.all (EFLTable.fastParent T7 3) = true := EFLTable.Lanes.lanes (by decide +kernel)

theorem k6_53 : D6_53.all (EFLTable.fastParent T7 3) = true := by
  simp only [D6_53, EFLTable.Tab.all, k6_53_0, k6_53_1, k6_53_2, k6_53_3, Bool.and_self]

end EFLOuter.O55_48_4_3_0_0
