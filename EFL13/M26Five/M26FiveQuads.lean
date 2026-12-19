module
public import EFL13.M26Five.Reserve26
@[expose] public section

namespace EFL13M26FiveQuads
open Finset EFL13Geometry EFL13M25TwoQuads
variable {Q : Family} {F : Line}

theorem weight4_colour26 (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4)
    (p11 : count Q 2 = 11) (q5 : count Q 4 = 5)
    (weight : ∑ L ∈ exterior Q F, (L.card - 1) = 4) :
    EFL13Completion.Colorable Q := by
  let A := anchored Q F
  let E := exterior Q F
  let X := E.filter (fun L => 3 ≤ L.card)
  have er (L : Line) (lE : L ∈ E) := rk L (mem_right lE)
  have ec : E.card = (atRank E 2).card + (atRank E 3).card + (atRank E 4).card := by
    simpa using m24_sum_rank er (fun _ => 1)
  have ew : (atRank E 2).card + 2*(atRank E 3).card + 3*(atRank E 4).card = 4 := by
    change (∑ L ∈ E, (L.card - 1)) = 4 at weight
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
    have p := rank_split26 (Q := Q) 2 f5 (by decide)
    have q := rank_split26 (Q := Q) 4 f5 (by decide)
    change (atRank A 2).card + (atRank E 2).card = _ at p
    change (atRank A 4).card + (atRank E 4).card = _ at q
    rw [p11] at p
    rw [q5] at q
    have budget : ((atRank A 4).card = 4 ∧ (atRank A 2).card ≤ 10 ∧ C.card = 0) ∨
        ((atRank A 4).card = 5 ∧ (atRank A 2).card ≤ 11) := by
      by_cases eq : (atRank E 4).card = 0
      · exact Or.inr ⟨by omega,by omega⟩
      · exact Or.inl ⟨by omega,by omega,by omega⟩
    have ca := anchored_plus26 g hF f5 rk budget ce small three
    have rs : ({B} : Family) ⊆ E := singleton_subset_iff.mpr (mem_filter.mp hB).1
    have cr := reserve_colour ca (reserved {B} rs (by
      intro L hl M hm ne
      rw [mem_singleton] at hl hm
      exact (ne (hl.trans hm.symm)).elim))
    apply convert26
    by_contra bad
    obtain ⟨H,hsub,badH,_,crit⟩ := EFLCritical.critical_core Q bad
    have noPair (L : Line) (lE : L ∈ E) (l2 : L.card = 2) (lH : L ∈ H) : False := by
      have incl : EFLCritical.neighbors Q L ⊆ EFLCritical.neighbors (A ∪ E) L := by
        intro M hm
        obtain ⟨mem,hit⟩ := mem_filter.mp hm
        obtain ⟨ne,mq⟩ := mem_erase.mp mem
        have nf : M ≠ F := by
          intro eq
          subst M
          exact (Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp lE).2 ▸ hit).ne_empty rfl
        refine mem_filter.mpr ⟨mem_erase.mpr ⟨ne,?_⟩,hit⟩
        change M ∈ anchored Q F ∪ exterior Q F
        rw [(m24_split_around Q F).1]
        exact mem_erase.mpr ⟨nf,mq⟩
      have b := exterior_pair_bound26 g f5 (D := E) Subset.rfl lE l2
      have m := card_le_card ((neigh_mono hsub L).trans incl)
      have d := crit L lH
      have pos := card_pos.mpr hx
      change (EFLCritical.neighbors (A ∪ E) L).card ≤ 10 + (E.card-1) at b
      omega
    apply badH (EFLCritical.restrict ?_ cr)
    intro L lH
    by_cases eq : L = F
    · subst L
      exact mem_union_right _ (mem_insert_self _ _)
    have part : L ∈ anchored Q F ∪ exterior Q F := by
      rw [(m24_split_around Q F).1]
      exact mem_erase.mpr ⟨eq,hsub lH⟩
    rcases mem_union.mp part with la | le
    · exact mem_union_left _ (mem_union_left _ la)
    · have lo : 3 ≤ L.card := by
        have b := er L le
        by_contra hn
        exact noPair L le (by omega) lH
      have lx : L ∈ X := mem_filter.mpr ⟨le,lo⟩
      by_cases lb : L = B
      · exact mem_union_right _ (mem_insert_of_mem (mem_singleton.mpr lb))
      · exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨lb,lx⟩))
  · have x0 : X.card = 0 := by
      by_contra hn
      exact hx (card_pos.mp (by omega))
    have pairs (L : Line) (le : L ∈ E) : L.card = 2 := by
      have b := er L le
      by_contra hn
      exact hx ⟨L,mem_filter.mpr ⟨le,by omega⟩⟩
    exact all_exterior_pairs26 g hF f5 rk p11 q5 (show E.card = 4 by omega) pairs
/-- The exact m=26 profile p=11, t=9, q=5, f=1 on thirteen points. -/
theorem m26_p11_t9_q5_f1_colorable (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (p11 : count Q 2 = 11) (t9 : count Q 3 = 9) (q5 : count Q 4 = 5) (f1 : count Q 5 = 1) :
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
  apply weight4_colour26 g hQ cF rk p11 q5
  apply m24_outer_weight g hQ cF
  rw [m24_sum_rank rk (fun k => k - 1),rem 2 (by decide),rem 3 (by decide),rem 4 (by decide)]
  omega

#check @m26_p11_t9_q5_f1_colorable
end EFL13M26FiveQuads
