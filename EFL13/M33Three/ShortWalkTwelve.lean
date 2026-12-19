module
public import EFL13.M33Three.ShortWalkObstruction
public import EFL13.M33Three.ShortWalkTwo
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q : Family}

theorem twelve (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (top : ∀ p, degree Q p ≤ 3) (t : count Q 3 = 12) : Colorable Q := by
  rcases six_or_colour lin sz cap top (by omega) t.le with done|⟨ok,x,dx⟩
  · exact done
  have total : ∑ p : Fin 13, degree Q p = 36 := by
    rw [incidence]
    simp only [univ_inter]
    have three (U : Line) (ht : U ∈ tri Q) : U.card = 3 := (mem_filter.mp ht).2
    change (tri Q).card = 12 at t
    rw [sum_congr rfl three,sum_const,smul_eq_mul,t]
  let B := univ.erase x
  have n : B.card = 12 := by rw [show B = univ.erase x from rfl,card_erase_of_mem (mem_univ x),
    card_univ,Fintype.card_fin]
  obtain ⟨y,hy,best⟩ := exists_min_image B (degree Q) (card_pos.mp (by omega))
  have m : (B.erase y).card = 11 := by rw [card_erase_of_mem hy,n]
  rw [← add_sum_erase _ _ (mem_univ x)] at total
  change degree Q x + ∑ p ∈ B, degree Q p = 36 at total
  rw [← add_sum_erase _ _ hy] at total
  have le := sum_le_sum (s:=B.erase y) (fun p _ => top p)
  rw [sum_const,smul_eq_mul,m] at le
  apply two lin sz cap top dx (y:=y) (by omega) _ t.le ok
  intro p px py
  have pb : p ∈ B := mem_erase.mpr ⟨px,mem_univ _⟩
  have pe : p ∈ B.erase y := mem_erase.mpr ⟨py,pb⟩
  have small := sum_le_sum (s:=(B.erase y).erase p) (fun q _ => top q)
  rw [sum_const,smul_eq_mul,card_erase_of_mem pe,m] at small
  rw [← add_sum_erase _ _ pe] at total
  have := best p pb
  try simp only [P] at total small
  omega

theorem twelve_through_thirteen (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (top : ∀ p, degree Q p ≤ 3) (t : 12 ≤ count Q 3) :
    Colorable Q := by
  by_cases eq : count Q 3 = 12
  · exact twelve lin sz cap top eq
  have total : ∑ p : Fin 13, degree Q p = count Q 3 * 3 := by
    rw [incidence]
    simp only [univ_inter]
    have three (U : Line) (ht : U ∈ tri Q) : U.card = 3 := (mem_filter.mp ht).2
    rw [sum_congr rfl three,sum_const,smul_eq_mul]
    rfl
  apply subcubic lin sz cap _ top (by omega)
  intro x
  have le := sum_le_sum (s:=univ.erase x) (fun p _ => top p)
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at le
  rw [← add_sum_erase _ _ (mem_univ x)] at total
  omega
end EFL13M33Three.Outside.Regular.Walk
