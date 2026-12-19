module
public import EFL13.Hard25
@[expose] public section

namespace EFL13M25
open Finset EFL13Geometry
variable {Q : Family}

theorem m25_p8_t12_q4_f1_colorable (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (p8 : count Q 2 = 8) (t12 : count Q 3 = 12) (q4 : count Q 4 = 4) (f1 : count Q 5 = 1) :
    EFL13Completion.Colorable Q := by
  obtain ⟨F,hF⟩ := card_eq_one.mp f1
  obtain ⟨hQ,cF⟩ := mem_filter.mp (hF ▸ mem_singleton_self F)
  have rk (L : Line) (hL : L ∈ Q.erase F) : 2 ≤ L.card ∧ L.card ≤ 4 := by
    obtain ⟨ne,hQ⟩ := mem_erase.mp hL
    refine ⟨size L hQ, ?_⟩
    have := cap L hQ
    by_contra hn
    have hm : L ∈ Q.filter (fun L => L.card = 5) := mem_filter.mpr ⟨hQ,by omega⟩
    rw [hF,mem_singleton] at hm
    exact ne hm
  have rem (k : Nat) (ne : k ≠ 5) : (m24_atRank (Q.erase F) k).card = count Q k := by
    change _ = (Q.filter (fun L => L.card = k)).card
    congr 1
    ext L
    by_cases eq : L = F
    · subst L
      simp [m24_atRank,cF,Ne.symm ne]
    · simp [m24_atRank,eq]
  have budget : ∑ L ∈ Q.erase F, (L.card - 1) = 44 := by
    rw [m24_sum_rank rk (fun k => k - 1),rem 2 (by decide),rem 3 (by decide),rem 4 (by decide),p8,t12,q4]
  let A := m24_anchored Q F
  let E := m24_exterior Q F
  let g : EFLLeeg15.Lineair Q := ⟨size,lin,cover⟩
  have ow := m24_outer_weight g hQ cF budget
  have ex_quad : (m24_atRank E 4).card ≤ 1 := by
    have d : ∑ L ∈ m24_atRank E 4, (L.card - 1) ≤ ∑ L ∈ E, (L.card - 1) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    rw [sum_congr rfl (fun L hL => by rw [(mem_filter.mp hL).2]),sum_const] at d
    change (m24_atRank E 4).card * 3 ≤ _ at d
    change ∑ L ∈ E, (L.card - 1) = 4 at ow
    omega
  have quad_union : m24_atRank A 4 ∪ m24_atRank E 4 = m24_atRank (Q.erase F) 4 := by
    change A.filter _ ∪ E.filter _ = (Q.erase F).filter _
    rw [← filter_union,(m24_split_around Q F).1]
  have qa : (m24_atRank A 4).card + (m24_atRank E 4).card = 4 := by
    have d : Disjoint (m24_atRank A 4) (m24_atRank E 4) :=
      (m24_split_around Q F).2.mono (filter_subset _ _) (filter_subset _ _)
    rw [← card_union_of_disjoint d,quad_union,rem 4 (by decide),q4]
  have aCol := anchored_colorable12 g hQ cF rk p8.le
    (show 3 ≤ (m24_atRank A 4).card by omega) (show (m24_atRank A 4).card ≤ 4 by omega)
  rcases colour_or_exterior size lin cover hQ cF budget aCol with done | two | four
  · exact done
  · obtain ⟨T,U,ne,ct,cu,meet,ext⟩ := two
    exact two_intersecting_exterior_triples_colorable size lin cover hQ cF rk p8.le
      q4 ext ne ct cu meet
  · obtain ⟨o,ce,hs⟩ := four
    exact four_exterior_pairs_star_colorable g hQ cF rk p8.le aCol ce hs


end EFL13M25
