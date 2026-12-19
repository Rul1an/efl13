module
public import EFL13.M33Three.TripleEnergy
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Finset
set_option maxHeartbeats 3200000
variable {Q : Family}
def weight60 (Q : Family) (T : Line) := ∑ x ∈ T, 60 / degree Q x

theorem total60 (Q : Family) :
    (∑ T ∈ tri Q, weight60 Q T) ≤ 780 := by
  have one (T : Line) : weight60 Q T =
      ∑ p : Fin 13, if p ∈ T then 60 / degree Q p else 0 := by
    rw [← sum_filter]
    simp [weight60]
  simp_rw [one]
  rw [sum_comm]
  have atMost (p : Fin 13) (_h : p ∈ univ) :
      (∑ T ∈ tri Q, if p ∈ T then 60 / degree Q p else 0) ≤ 60 := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact Nat.mul_div_le 60 (degree Q p)
  exact (sum_le_sum atMost).trans (by simp)

theorem central60 (many : 0 < count Q 3) :
    ∃ T ∈ tri Q, count Q 3 * weight60 Q T ≤ 780 := by
  obtain ⟨T,ht,best⟩ := exists_min_image (tri Q) (weight60 Q) (card_pos.mp many)
  have bd := (sum_le_sum best).trans (total60 Q)
  rw [sum_const,smul_eq_mul] at bd
  exact ⟨T,ht,bd⟩

theorem ordered60 {T : Line} (h : T ∈ tri Q) :
    ∃ a b c : Fin 13, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a,b,c} ∧
      degree Q c ≤ degree Q b ∧ degree Q b ≤ degree Q a := by
  have size := (mem_filter.mp h).2
  obtain ⟨a,ma,hi⟩ := exists_max_image T (degree Q) (card_pos.mp (by omega))
  obtain ⟨b,c,bc,eq⟩ := card_eq_two.mp (show (T.erase a).card = 2 by
    rw [card_erase_of_mem ma,size])
  have mb := mem_erase.mp (show b ∈ T.erase a by rw [eq];simp)
  have mc := mem_erase.mp (show c ∈ T.erase a by rw [eq];simp)
  have e : T = {a,b,c} := by rw [← eq,insert_erase ma]
  rcases le_total (degree Q c) (degree Q b) with u|u
  · exact ⟨a,b,c,mb.1.symm,mc.1.symm,bc,e,u,hi b mb.2⟩
  exact ⟨a,c,b,mc.1.symm,mb.1.symm,bc.symm,by rw [pair_comm c b,e],u,hi c mc.2⟩

structure Centre60 (Q : Family) (T : Line) (a b c : Fin 13) : Prop where
  mem : T ∈ tri Q
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  shape : T = {a,b,c}
  sorted : degree Q c ≤ degree Q b ∧ degree Q b ≤ degree Q a
  positive : 1 ≤ degree Q c
  cap : degree Q a ≤ 6
  weight : count Q 3 * (60 / degree Q a + 60 / degree Q b + 60 / degree Q c) ≤ 780
  tally : degree Q a + degree Q b + degree Q c + (away Q T).card = count Q 3 + 2

theorem choose60 (lin : Linear Q) (many : 0 < count Q 3) :
    ∃ T a b c, Centre60 Q T a b c := by
  obtain ⟨T,h,w⟩ := central60 many
  obtain ⟨a,b,c,ab,ac,bc,e,lo,hi⟩ := ordered60 h
  have pos : 0 < degree Q c := card_pos.mpr ⟨T,mem_filter.mpr ⟨h,by simp [e]⟩⟩
  have z := hits_exact lin h
  have sum3 (f : Fin 13 → ℕ) : (∑ x ∈ T, f x) = f a + f b + f c := by
    simp [e,ab,ac,bc,Nat.add_assoc]
  unfold weight60 at w
  rw [sum3] at w z
  exact ⟨T,a,b,c,h,ab,ac,bc,e,⟨lo,hi⟩,pos,degree_le_six lin a,w,z⟩
end EFL13M33Three.Outside
