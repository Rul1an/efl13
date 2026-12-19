module
public import EFL13.M26Three.FivePairs26
@[expose] public section

namespace EFL13M26ThreeQuads
open Finset EFL13Geometry EFL13M25TwoQuads EFL13M26FiveQuads
variable {Q : Family} {F : Line}

theorem weight5_colour26 (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (p8 : count Q 2 = 8) (q3 : count Q 4 = 3)
    (weight : ∑ L ∈ exterior Q F, (L.card - 1) = 5) :
    EFL13Completion.Colorable Q := by
  let A := anchored Q F
  let E := exterior Q F
  let X := E.filter (fun L => 3 ≤ L.card)
  have er (L : Line) (lE : L ∈ E) := rk L (mem_right lE)
  have ec : E.card = (atRank E 2).card + (atRank E 3).card + (atRank E 4).card := by
    simpa using m24_sum_rank er (fun _ => 1)
  have ew : (atRank E 2).card + 2*(atRank E 3).card + 3*(atRank E 4).card = 5 := by
    change (∑ L ∈ E, (L.card - 1)) = 5 at weight
    rw [m24_sum_rank er (fun k => k - 1)] at weight
    simpa [Nat.mul_comm] using weight
  have xc : X.card = (atRank E 3).card + (atRank E 4).card := by
    have eq : X = atRank E 3 ∪ atRank E 4 := by
      ext L
      simp only [X,m24_atRank,mem_filter,mem_union]
      constructor
      · rintro ⟨le,k⟩
        have b := er L le
        by_cases e : L.card = 3
        · exact Or.inl ⟨le,e⟩
        · exact Or.inr ⟨le,by omega⟩
      · rintro (⟨le,e⟩ | ⟨le,e⟩) <;> exact ⟨le,by omega⟩
    rw [eq,card_union_of_disjoint]
    exact disjoint_left.mpr fun L l3 l4 => by
      have u := (mem_filter.mp l3).2
      have v := (mem_filter.mp l4).2
      omega
  have p := rank_split26 (Q := Q) 2 f5 (by decide)
  change (atRank A 2).card + (atRank E 2).card = _ at p
  rw [p8] at p
  let D := atRank E 2
  have de : D ⊆ E := filter_subset _ _
  have pairs (L : Line) (lD : L ∈ D) := (mem_filter.mp lD).2
  have part (L : Line) (le : L ∈ E) : L ∈ X ∨ L ∈ D := by
    have r := er L le
    by_cases k : L.card = 2
    · exact Or.inr (mem_filter.mpr ⟨le,k⟩)
    · exact Or.inl (mem_filter.mpr ⟨le,by omega⟩)
  by_cases hx : X.Nonempty
  · obtain ⟨B,hB,maxB⟩ := exists_max_image X (fun L => L.card) hx
    let C := X.erase B
    have cc : C.card = X.card-1 := card_erase_of_mem hB
    have ce : C ⊆ E := (erase_subset _ _).trans (filter_subset _ _)
    have small : C.card ≤ 1 := by omega
    have three (L : Line) (lC : L ∈ C) : L.card = 3 := by
      obtain ⟨ne,lX⟩ := mem_erase.mp lC
      obtain ⟨le,lo⟩ := mem_filter.mp lX
      have sub : ({L,B} : Family) ⊆ E :=
        insert_subset le (singleton_subset_iff.mpr (mem_filter.mp hB).1)
      have cap := sum_le_sum_of_subset_of_nonneg sub
        (fun M _ _ => Nat.zero_le (M.card - 1))
      rw [sum_insert (by simpa using ne),sum_singleton,weight] at cap
      have upper := maxB L lX
      omega
    by_cases e3 : E.card ≤ 3
    · have he : B ∈ E := (mem_filter.mp hB).1
      have rb : ({B} : Family) ⊆ E := singleton_subset_iff.mpr he
      apply small_exterior g hF f5 rk q3 e3 rb ce _ small _ _ de pairs
      · intro L hl M hm ne
        rw [mem_singleton] at hl hm
        exact (ne (hl.trans hm.symm)).elim
      · by_cases cpos : C.Nonempty
        · have one : C.card = 1 := by
            have := card_pos.mpr cpos
            omega
          obtain ⟨T,eq⟩ := card_eq_one.mp one
          have t := three T (eq ▸ mem_singleton_self T)
          simpa [eq] using t.le
        · have eq := not_nonempty_iff_eq_empty.mp cpos
          simp [eq]
      · intro L le
        rcases part L le with lx | ld
        · by_cases eq : L = B
          · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr eq))
          · exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨eq,lx⟩))
        · exact mem_union_right _ ld
    · have x1 : X.card = 1 := by
        have := card_pos.mpr hx
        omega
      have eq : X = {B} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hB) (by simp [x1])).symm
      have b3 : B.card = 3 := by
        have lo := (mem_filter.mp hB).2
        have be := (mem_filter.mp hB).1
        by_contra hn
        have r := er B be
        have b4 : B ∈ atRank E 4 := mem_filter.mpr ⟨be,by omega⟩
        have c4 := card_pos.mpr ⟨B,b4⟩
        omega
      exact triple_three_pairs g hF f5 rk (by change (atRank A 2).card ≤ 5; omega) q3 (mem_filter.mp hB).1 b3 de pairs
        (show D.card ≤ 3 by change (atRank E 2).card ≤ 3; omega) (by
          intro L le
          rw [← eq]
          exact mem_union.mpr (part L le))
  · have x0 : X.card = 0 := by
      by_contra hn
      exact hx (card_pos.mp (by omega))
    have pair (L : Line) (le : L ∈ E) : L.card = 2 :=
      pairs L ((part L le).resolve_left (fun lx => hx ⟨L,lx⟩))
    exact five_pairs g hF f5 rk q3 (by change (atRank A 2).card ≤ 3; omega) (show E.card = 5 by omega) pair
/-- The exact m=26 profile p=8, t=14, q=3, f=1 on thirteen points. -/
theorem m26_p8_t14_q3_f1_colorable (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (p8 : count Q 2 = 8) (t14 : count Q 3 = 14) (q3 : count Q 4 = 3) (f1 : count Q 5 = 1) :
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
  let g : EFLLeeg15.Lineair Q := ⟨size,lin,cover⟩
  apply weight5_colour26 g hQ cF rk p8 q3
  apply exterior_weight g hQ cF rk
  rw [m24_sum_rank rk (fun k => k - 1),rem 2 (by decide),rem 3 (by decide),rem 4 (by decide)]
  omega

#check @m26_p8_t14_q3_f1_colorable
end EFL13M26ThreeQuads
