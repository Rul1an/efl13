module
public import EFL13.M33Three.RidgeSum
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Ridge
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve FlatCut
variable {Q S : Family} {T A B : Line} {x y a b p q u v w z : Fin 13}
def types : List (ℕ × ℕ × ℕ) :=
  [(1,5,5),(2,4,5),(3,3,5),(3,4,4),
   (1,5,6),(2,4,6),(2,5,5),(3,3,6),(3,4,5),(4,4,4),
   (1,6,6),(2,5,6),(3,4,6),(3,5,5),(4,4,5),
   (2,6,6),(3,5,6),(4,4,6),(4,5,5),
   (3,6,6),(4,5,6),(5,5,5)]

theorem order (f : Fin 13 → ℕ) (size : T.card = 3) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a,b,c} ∧ f a ≤ f b ∧ f b ≤ f c := by
  obtain ⟨a,atT,best⟩ := exists_min_image T f (card_pos.mp (by omega))
  obtain ⟨b,c,bc,eq⟩ := card_eq_two.mp (show (T.erase a).card = 2 by
    rw [card_erase_of_mem atT,size])
  obtain ⟨ba,bt⟩ := mem_erase.mp (show b ∈ T.erase a by rw [eq];simp)
  obtain ⟨ca,ct⟩ := mem_erase.mp (show c ∈ T.erase a by rw [eq];simp)
  have e : T = {a,b,c} := by rw [← eq,insert_erase atT]
  rcases le_total (f b) (f c) with h|h
  · exact ⟨a,b,c,ba.symm,ca.symm,bc,e,best b bt,h⟩
  exact ⟨a,c,b,ca.symm,ba.symm,bc.symm,by rw [e,pair_comm b c],best c ct,h⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 800000 in
theorem table (a b c : ℕ) (sa : 1 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (sc : c ≤ 6)
    (lo : 11 ≤ a+b+c) (hi : a+b+c ≤ 15) (cap : a+b+c = 11 → c ≤ 5) :
    (a,b,c) ∈ types := by
  have hit : ∀ i j k : Fin 7, 1 ≤ i.val → i.val ≤ j.val → j.val ≤ k.val →
      11 ≤ i.val + j.val + k.val → i.val + j.val + k.val ≤ 15 →
      (i.val + j.val + k.val = 11 → k.val ≤ 5) → (i.val,j.val,k.val) ∈ types := by
    decide +kernel
  exact hit ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ sa ab bc lo hi cap

def Remainder (Q : Family) :=
  125 ≤ energy Q ∧ ∃ T ∈ tri Q, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a,b,c} ∧
    (degree Q a,degree Q b,degree Q c) ∈ types ∧
    (∀ L ∈ tri Q, (∑ p ∈ L, degree Q p) ≤ ∑ p ∈ T, degree Q p) ∧
    (EFL13M33Three.Outside.away Q T).card ≤ 4

theorem restrict (lin : Linear Q) (t : count Q 3 = 13) (r : Last.Remainder Q) :
    Remainder Q := by
  obtain ⟨e,U,hu,away,_⟩ := r
  obtain ⟨T,ht,best⟩ := exists_max_image (tri Q) (fun L => ∑ p ∈ L, degree Q p) ⟨U,hu⟩
  obtain ⟨a,b,c,ab,ac,bc,eq,le,lt⟩ := order (degree Q) (mem_filter.mp ht).2
  have large := best U hu
  have u := hits_exact lin hu
  have v := hits_exact lin ht
  have sum : (∑ p ∈ T, degree Q p) = degree Q a + degree Q b + degree Q c := by
    rw [eq,sum_insert (by simp [ab,ac]),sum_insert (by simp [bc]),sum_singleton,add_assoc]
  have pos : 1 ≤ degree Q a := card_pos.mpr ⟨T,mem_filter.mpr ⟨ht,by simp [eq]⟩⟩
  refine ⟨e,T,ht,a,b,c,ab,ac,bc,eq,?_,best,by omega⟩
  apply table _ _ _ pos le lt (degree_le_six lin c) (by omega) (by omega)
  intro exact11
  exact top lin t (fun L hl => (best L hl).trans (by omega)) c
end EFL13M33Three.Outside.Regular.Ridge
