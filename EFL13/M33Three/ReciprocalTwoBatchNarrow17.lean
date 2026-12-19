module
public import EFL13.M33Three.ReciprocalTwoBatchWindow17
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Finset
set_option maxHeartbeats 6400000
variable {Q : Family}

theorem uniqueThree17 (t : count Q 3 = 17) (low : ∀ x, degree Q x ≤ 4) :
    ∃ x, degree Q x = 3 ∧ ∀ y, y ≠ x → degree Q y = 4 := by
  let d := degree Q
  have total : ∑ p : Fin 13, d p = 51 := by
    have sz (U : Line) (ht : U ∈ tri Q) : U.card = 3 := (mem_filter.mp ht).2
    unfold d
    rw [incidence]
    simp only [univ_inter]
    rw [sum_congr rfl sz,sum_const,smul_eq_mul]
    change (tri Q).card = 17 at t
    rw [t]
  have budget (p : Fin 13) : ∑ y ∈ univ.erase p, d y = 51 - d p := by
    have := add_sum_erase univ d (mem_univ p)
    omega
  have deficit : ∃ x, d x < 4 := by
    by_contra! h
    have u := sum_le_sum (s:=univ) (fun x _ => h x)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at u
    omega
  obtain ⟨x,hx⟩ := deficit
  have bd := sum_le_sum (s:=univ.erase x) (fun p _ => low p)
  change ∑ y ∈ univ.erase x, d y ≤ _ at bd
  rw [budget,sum_const,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin,smul_eq_mul] at bd
  refine ⟨x,show d x = 3 by omega,?_⟩
  intro y ne
  have mem : y ∈ univ.erase x := mem_erase.mpr ⟨ne,mem_univ _⟩
  have b := sum_le_sum (s:=(univ.erase x).erase y) (fun p _ => low p)
  rw [sum_const,card_erase_of_mem mem,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin,smul_eq_mul] at b
  have v := add_sum_erase (univ.erase x) d mem
  rw [budget] at v
  have := low y
  unfold d at *
  omega

theorem narrow17 (lin : Linear Q) (t : count Q 3 = 17) (n : narrow18 Q) :
    ∃ T a b c, Centre60 Q T a b c ∧
      (((degree Q a,degree Q b,degree Q c,(away Q T).card) ∈
        [(5,5,3,6),(6,5,3,5),(6,6,3,4)]) ∨
       (degree Q a = 4 ∧ degree Q b = 4 ∧ degree Q c = 4 ∧ (away Q T).card = 7 ∧
         ∃ x, degree Q x = 3 ∧ ∀ y, y ≠ x → degree Q y = 4)) := by
  obtain ⟨T,a,b,c,h,m⟩ := window17 lin t
  refine ⟨T,a,b,c,h,?_⟩
  rcases m with m|⟨low,x,y,z,s⟩
  · have bound : 4 ≤ degree Q c → degree Q a ≤ 4 := by
      intro hi
      obtain ⟨cb,ba⟩ := h.sorted
      apply n T h.mem _ a (by simp [h.shape])
      intro i v
      apply upper18_iff.mpr
      simp only [h.shape,mem_insert,mem_singleton] at v
      rcases v with rfl|rfl|rfl <;> omega
    left
    simp only [large17,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m ⊢
    omega
  exact Or.inr ⟨x,y,z,s,uniqueThree17 t low⟩

end EFL13M33Three.Outside
