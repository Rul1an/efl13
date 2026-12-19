module
public import EFL13.M33Three.ReciprocalStar
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Finset
variable {Q : Family}
set_option maxHeartbeats 3200000
theorem pairBudget (lin : Linear Q) (H : Line) :
    (∑ T ∈ tri Q, (H ∩ T).card.choose 2) ≤ H.card.choose 2 := by
  let f := fun T : Line => powersetCard 2 (H ∩ T)
  have incl : (tri Q).biUnion f ⊆ powersetCard 2 H := by
    intro X h
    obtain ⟨T,_,m⟩ := mem_biUnion.mp h
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp m
    exact mem_powersetCard.mpr ⟨sub.trans inter_subset_left,sz⟩
  have dis (T) (m : T ∈ tri Q) (U) (n : U ∈ tri Q) (ne : T ≠ U) : Disjoint (f T) (f U) := by
    apply disjoint_left.mpr
    intro X u v
    obtain ⟨st,sz⟩ := mem_powersetCard.mp u
    have su := (mem_powersetCard.mp v).1
    have h : X ⊆ T ∩ U := subset_inter (st.trans inter_subset_right) (su.trans inter_subset_right)
    have b := (card_le_card h).trans (lin T (mem_filter.mp m).1 U (mem_filter.mp n).1 ne)
    omega
  have bound := card_le_card incl
  rw [card_biUnion dis] at bound
  simpa only [f,card_powersetCard] using bound

def sixSet (Q : Family) : Line := univ.filter (fun x => degree Q x = 6)
theorem sixLimit (lin : Linear Q) (t : count Q 3 ≤ 19) : (sixSet Q).card ≤ 4 := by
  by_contra! h
  obtain ⟨H,sub,size⟩ := exists_subset_card_eq (show 5 ≤ (sixSet Q).card by omega)
  have six (x) (m : x ∈ H) : degree Q x = 6 := (mem_filter.mp (sub m)).2
  have b (T) (m : T ∈ tri Q) : (H ∩ T).card ≤ 1 + (H ∩ T).card.choose 2 := by
    have z := (card_le_card (inter_subset_right : H ∩ T ⊆ T)).trans_eq (mem_filter.mp m).2
    have e : ∀ i : Fin 4, i.val ≤ 1 + i.val.choose 2 := by decide +kernel
    exact e ⟨_,Nat.lt_succ_of_le z⟩
  have cap := sum_le_sum b
  rw [← incidence,sum_congr rfl six,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,size] at cap
  have pairs := pairBudget lin H
  rw [size] at pairs
  change _ ≤ 10 at pairs
  change (tri Q).card ≤ 19 at t
  omega
end EFL13M33Three.Outside
