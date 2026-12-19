module
public import EFL13.M33Three.Cost127Equality
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

def ordinary (Q : Family) := (tri Q).filter fun T => (normal Q ∩ T).card = 2
def mixed (Q : Family) := (tri Q).filter fun T => (normal Q ∩ T).card = 1

theorem counts (d : Data Q) : (ordinary Q).card = 3 ∧ (mixed Q).card = 3 := by
  let n (T : Line) := (normal Q ∩ T).card
  let a (T : Line) := if n T = 2 then 1 else 0
  let b (T : Line) := if n T = 1 then 1 else 0
  have typ (T) (ht : T ∈ tri Q) :
      n T = 2 * a T + b T ∧ (low Q 4 ∩ T).card + a T + b T = 2 := by
    rcases classify d ht with e|e|e <;> simp [n,a,b,e.1,e.2]
  have aa := sum_congr rfl (fun T ht => (typ T ht).1)
  have bb := sum_congr rfl (fun T ht => (typ T ht).2)
  have three (p) (hp : p ∈ normal Q) : degree Q p = 3 := (mem_filter.mp hp).2
  have four (p) (hp : p ∈ low Q 4) : degree Q p = 4 := (mem_filter.mp hp).2
  have ct : (tri Q).card = 13 := d.count13
  unfold a b n at aa bb
  rw [← incidence,sum_congr rfl three,sum_const,smul_eq_mul,d.sizes.2.1,sum_add_distrib,← mul_sum,
    ← card_filter,← card_filter] at aa
  rw [sum_add_distrib,sum_add_distrib,← incidence,sum_congr rfl four,sum_const,smul_eq_mul,
    d.sizes.2.2,← card_filter,← card_filter,sum_const,smul_eq_mul,ct] at bb
  unfold ordinary mixed
  omega
theorem full (d : Data Q) :
    (ordinary Q).image (fun T => normal Q ∩ T) = (normal Q).powersetCard 2 := by
  have inj : Set.InjOn (fun T => normal Q ∩ T) ↑(ordinary Q) := by
    intro A a B b eq
    obtain ⟨ta,na⟩ := mem_filter.mp a
    obtain ⟨tb,_⟩ := mem_filter.mp b
    change normal Q ∩ A = normal Q ∩ B at eq
    by_contra ne
    have le := (card_le_card (show normal Q ∩ A ⊆ A ∩ B from
      subset_inter inter_subset_right (by rw [eq]; exact inter_subset_right))).trans
      (d.lin A (mem_filter.mp ta).1 B (mem_filter.mp tb).1 ne)
    omega
  apply eq_of_subset_of_card_le
  · intro P hp
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hp
    exact mem_powersetCard.mpr ⟨inter_subset_left,(mem_filter.mp ht).2⟩
  rw [card_image_of_injOn inj,card_powersetCard,d.sizes.2.1,(counts d).1]
  decide

end EFL13M33Three.Outside.Regular.Cost127
