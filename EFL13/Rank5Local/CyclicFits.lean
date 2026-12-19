module
public import EFL13.Rank5Local.CyclicModel
@[expose] public section
namespace EFLCyclicSupply
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
theorem fit0 (j : Fin 15) : Fits (choice 0 j) (perfect 0) (perfect j) := by
  fin_cases j <;> unfold Fits <;> decide +kernel
theorem fit1 (j : Fin 15) : Fits (choice 1 j) (perfect 1) (perfect j) := by
  fin_cases j <;> unfold Fits <;> decide +kernel
theorem fit2 (j : Fin 15) : Fits (choice 2 j) (perfect 2) (perfect j) := by
  fin_cases j <;> unfold Fits <;> decide +kernel
theorem fit3 (j : Fin 15) : Fits (choice 3 j) (perfect 3) (perfect j) := by
  fin_cases j <;> unfold Fits <;> decide +kernel
theorem fit4 (j : Fin 15) : Fits (choice 4 j) (perfect 4) (perfect j) := by
  fin_cases j <;> unfold Fits <;> decide +kernel
theorem fit5 (j : Fin 15) : Fits (choice 5 j) (perfect 5) (perfect j) := by
  fin_cases j <;> unfold Fits <;> decide +kernel
theorem fit6 (j : Fin 15) : Fits (choice 6 j) (perfect 6) (perfect j) := by
  fin_cases j <;> unfold Fits <;> decide +kernel
theorem fit7 (j : Fin 15) : Fits (choice 7 j) (perfect 7) (perfect j) := by
  fin_cases j <;> unfold Fits <;> decide +kernel
theorem fit8 (j : Fin 15) : Fits (choice 8 j) (perfect 8) (perfect j) := by
  fin_cases j <;> unfold Fits <;> decide +kernel
theorem fit9 (j : Fin 15) : Fits (choice 9 j) (perfect 9) (perfect j) := by
  fin_cases j <;> unfold Fits <;> decide +kernel
theorem fit10 (j : Fin 15) : Fits (choice 10 j) (perfect 10) (perfect j) := by
  fin_cases j <;> unfold Fits <;> decide +kernel
theorem fit11 (j : Fin 15) : Fits (choice 11 j) (perfect 11) (perfect j) := by
  fin_cases j <;> unfold Fits <;> decide +kernel
theorem fit12 (j : Fin 15) : Fits (choice 12 j) (perfect 12) (perfect j) := by
  fin_cases j <;> unfold Fits <;> decide +kernel
theorem fit13 (j : Fin 15) : Fits (choice 13 j) (perfect 13) (perfect j) := by
  fin_cases j <;> unfold Fits <;> decide +kernel
theorem fit14 (j : Fin 15) : Fits (choice 14 j) (perfect 14) (perfect j) := by
  fin_cases j <;> unfold Fits <;> decide +kernel
theorem fit_table (i j : Fin 15) : Fits (choice i j) (perfect i) (perfect j) := by
  fin_cases i <;> first | exact fit0 j | exact fit1 j | exact fit2 j | exact fit3 j | exact fit4 j | exact fit5 j | exact fit6 j | exact fit7 j | exact fit8 j | exact fit9 j | exact fit10 j | exact fit11 j | exact fit12 j | exact fit13 j | exact fit14 j
end EFLCyclicSupply
