module
import all Mathlib.Data.List.Sort
public import EFL13.Outer.Fast
public import EFL13.Outer.OuterFinal
public import EFL13.Outer.O63_57_5_1_0_0.D5_1
public import EFL13.Outer.O63_57_5_1_0_0.T6
@[expose] public section
namespace EFLOuter.O63_57_5_1_0_0
open EFLOuter

theorem k5_1_0 : D5_1_0.all (parentOK T6 3) = true := by
  rw [← fastParent_eq]
  decide +kernel

theorem k5_1_1 : D5_1_1.all (parentOK T6 3) = true := by
  rw [← fastParent_eq]
  decide +kernel

theorem k5_1_2 : D5_1_2.all (parentOK T6 3) = true := by
  rw [← fastParent_eq]
  decide +kernel

theorem k5_1_3 : D5_1_3.all (parentOK T6 3) = true := by
  rw [← fastParent_eq]
  decide +kernel

theorem k5_1_4 : D5_1_4.all (parentOK T6 3) = true := by
  rw [← fastParent_eq]
  decide +kernel

theorem k5_1 : D5_1.all (parentOK T6 3) = true := by
  simp only [D5_1, Tab.all, k5_1_0, k5_1_1, k5_1_2, k5_1_3, k5_1_4, Bool.and_self]

end EFLOuter.O63_57_5_1_0_0
