module
import all Mathlib.Data.List.Sort
public import EFL13.Outer.Fast
public import EFL13.Outer.OuterFinal
public import EFL13.Outer.O63_57_5_1_0_0.D5_5
public import EFL13.Outer.O63_57_5_1_0_0.T6
@[expose] public section
namespace EFLOuter.O63_57_5_1_0_0
open EFLOuter

theorem k5_5_0 : D5_5_0.all (parentOK T6 3) = true := by
  rw [← fastParent_eq]
  decide +kernel

theorem k5_5_1 : D5_5_1.all (parentOK T6 3) = true := by
  rw [← fastParent_eq]
  decide +kernel

theorem k5_5_2 : D5_5_2.all (parentOK T6 3) = true := by
  rw [← fastParent_eq]
  decide +kernel

theorem k5_5_3 : D5_5_3.all (parentOK T6 3) = true := by
  rw [← fastParent_eq]
  decide +kernel

theorem k5_5_4 : D5_5_4.all (parentOK T6 3) = true := by
  rw [← fastParent_eq]
  decide +kernel

theorem k5_5 : D5_5.all (parentOK T6 3) = true := by
  simp only [D5_5, Tab.all, k5_5_0, k5_5_1, k5_5_2, k5_5_3, k5_5_4, Bool.and_self]

end EFLOuter.O63_57_5_1_0_0
