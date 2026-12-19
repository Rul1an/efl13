module
public import EFL13.M33Three.FiveBlank
public import EFL13.M33Three.FivePlan245
public import EFL13.M33Three.FivePlan335
public import EFL13.M33Three.TriFiveFinish

@[expose] public section
namespace EFL13M33Three.TriFive
open Tri345 FourRepair EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular FiveBoard
variable {Q H : Family} {T A B C : Line} {a b c k x y z : Fin 13} {g : Line → Fin 13}

set_option maxHeartbeats 600000 in
theorem extendFive : Extension := by
  intro Q lin t cov sz cap a b c ab ac bc T eq ht da sm db dc g low pg
  have ra := rowCount ht (show a ∈ T by simp [eq])
  have rb := rowCount ht (show b ∈ T by simp [eq])
  have rc := rowCount ht (show c ∈ T by simp [eq])
  obtain ⟨k,lk,free⟩ := chooseBlank (H := core Q T) eq g (by omega)
  have na : (adj Q a).card = 2 := by have := adj_size lin cov cap a;omega
  have nb := adj_size lin cov cap b
  have nc := adj_size lin cov cap c
  have four : (away Q T).card = 4 := by
    have := hits_exact lin ht
    have sum : ∑ p ∈ T, degree Q p = 11 := by
      simp only [eq,sum_insert (show a ∉ ({b,c} : Line) by simp [ab,ac]),
        sum_insert (show b ∉ ({c} : Line) by simp [bc]),sum_singleton]
      omega
    omega
  have plans : ∃ ms, Plan Q T g k a b c ms := by
    by_cases h : degree Q c = 2
    · exact plan245 lin bc eq ht h na (by omega) (by omega) four low pg lk free
    exact plan335 lin bc eq ht (by omega) (by omega) na (by omega) (by omega) four g k
  obtain ⟨ms,plan⟩ := plans
  exact finishPlan lin sz cap ab ac bc eq ht low pg lk free na plan
end EFL13M33Three.TriFive
