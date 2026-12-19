module
public import EFL13.M33Three.ReciprocalMass
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Six
open EFL13Geometry Finset
variable {Q : Family}
set_option maxHeartbeats 6400000

def single (Q : Family) := (tri Q).filter (fun T => (upper18 Q ∩ T).card = 1)
def double (Q : Family) := (tri Q).filter (fun T => (upper18 Q ∩ T).card = 2)

theorem split (t : count Q 3 = 18)
    (shape : ∀ T ∈ tri Q, (upper18 Q ∩ T).card ∈ ({1,2} : Finset ℕ))
    (n : (double Q).card = 15) : (single Q).card = 3 := by
  have eq : single Q = tri Q \ double Q := by
    ext T
    by_cases h : T ∈ tri Q
    · have u := shape _ h
      simp only [mem_insert,mem_singleton] at u
      rcases u with e|e <;> simp [single,double,h,e]
    simp [single,double,h]
  rw [eq,card_sdiff_of_subset (show double Q ⊆ tri Q from filter_subset _ _),n]
  change (tri Q).card = 18 at t
  omega

theorem atLeastFive (lin : EFL13Geometry.Linear Q) (size : (upper18 Q).card = 6)
    (n : (double Q).card = 15) (x) (hx : x ∈ upper18 Q) :
    5 ≤ ((double Q).filter (x ∈ ·)).card := by
  let H := (upper18 Q).erase x
  let B := (double Q).filter (x ∈ ·)
  let A := double Q \ B
  have subset : A ⊆ tri Q := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).1
  have cost (T) (h : T ∈ A) : (H ∩ T).card.choose 2 = 1 := by
    obtain ⟨d,b⟩ := mem_sdiff.mp h
    have no : x ∉ T := fun m => b (mem_filter.mpr ⟨d,m⟩)
    have eq : H ∩ T = upper18 Q ∩ T := by
      ext y
      simp only [H,mem_inter,mem_erase]
      exact ⟨fun z => ⟨z.1.2,z.2⟩,fun z =>
        ⟨⟨fun e => no (e ▸ z.2),z.1⟩,z.2⟩⟩
    rw [eq,(mem_filter.mp d).2];decide
  have bound := (sum_le_sum_of_subset_of_nonneg subset
    (f := fun T => (H ∩ T).card.choose 2) (fun _ _ _ => Nat.zero_le _)).trans (pairBudget lin H)
  have hc : H.card = 5 := by unfold H; rw [card_erase_of_mem hx,size]
  rw [sum_congr rfl cost,sum_const,smul_eq_mul,mul_one,hc] at bound
  change (double Q \ B).card ≤ 10 at bound
  rw [card_sdiff_of_subset (show B ⊆ double Q from filter_subset _ _),n] at bound
  change 5 ≤ B.card
  omega

theorem oneSpecial (lin : EFL13Geometry.Linear Q) (size : (upper18 Q).card = 6)
    (n : (double Q).card = 15) (x) (hx : x ∈ upper18 Q) :
    ((single Q).filter (x ∈ ·)).card ≤ 1 := by
  let A := (single Q).filter (x ∈ ·)
  let B := (double Q).filter (x ∈ ·)
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro T a b
    have := (mem_filter.mp (mem_filter.mp a).1).2
    have := (mem_filter.mp (mem_filter.mp b).1).2
    omega
  have sub : A ∪ B ⊆ (tri Q).filter (x ∈ ·) := by
    intro T h
    rcases mem_union.mp h with m|m <;>
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩
  have upper := (card_le_card sub).trans (degree_le_six lin x)
  rw [card_union_of_disjoint dis] at upper
  have lower : 5 ≤ B.card := atLeastFive lin size n x hx
  change A.card ≤ 1
  omega
end EFL13M33Three.Outside.SmallBook.Six
