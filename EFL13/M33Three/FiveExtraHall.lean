module
public import EFL13.M33Three.FiveExtraLift

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset LL
variable {G : Board} {U : Line} {I J : Type} [Fintype I] [Fintype J]
    {M : J → Line} {c : J → Shade}

theorem Pool.tight (P : Pool G U 5 M c) (few : Fintype.card J ≤ 3)
    (priv : ∀ i j, 5 ≤ (missed G (c i)).card → c i = c j → i=j)
    (two : Fintype.card I = 2) : Plan I G U M c := by
  classical
  let V (x : ↥U) := fibre G x.val
  have off (b) : ∃ x, b ∉ V x := by
    obtain ⟨x,hx,t⟩ := P.thin b
    exact ⟨⟨x,hx⟩,fun h => t (mem_filter.mp h).2⟩
  obtain ⟨f,safe,row,diff⟩ := twoRows V (by simpa using P.three)
    (fun z => P.wide _ z.property) off two.le
  let A (j) := allowed (G \ taken f) (M j) (c j)
  have pick : ∃ h : J → Cell, Function.Injective h ∧ ∀ j, h j ∈ A j := by
    apply (all_card_le_biUnion_card_iff_existsInjective' A).mp
    intro T
    by_contra! fail
    let D := G \ (taken f ∪ T.biUnion A)
    have bound : (taken f).card ≤ 6 := by
      unfold taken
      apply card_image_le.trans
      rw [card_univ,Fintype.card_prod,two,Fintype.card_coe,P.three]
    have hi := (card_le_univ T).trans few
    have low : 13 ≤ D.card + T.card := by
      have u := card_union_le (taken f) (T.biUnion A)
      have v : G.card - (taken f ∪ T.biUnion A).card ≤ D.card := le_card_sdiff _ _
      have w := P.total
      omega
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
    have ends (j) : (D.filter (fun z => z.1 ∈ M j)).card ≤ 5 := by
      let H := fun z : Cell => z.1 ∈ M j
      have sub : D.filter H ⊆ G.filter H := filter_subset_filter _ sdiff_subset
      have q := P.ends j
      have m := P.meet j
      by_cases z : (U ∩ M j).card = 0
      · exact (card_le_card sub).trans (by simpa [z] using q)
      obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
      obtain ⟨u,v⟩ := mem_inter.mp hx
      let y : ↥U := ⟨x,u⟩
      have lt : D.filter H ⊂ G.filter H := by
        refine ⟨sub,fun back => ?_⟩
        have h : (x,f i y) ∈ G.filter H := mem_filter.mpr ⟨(mem_filter.mp (safe i y)).2,v⟩
        exact (mem_sdiff.mp (mem_filter.mp (back h)).1).2
          (mem_union_left _ (mem_image.mpr ⟨(i,y),mem_univ _,rfl⟩))
      have l := card_lt_card lt
      unfold H at l
      omega
    let W (j) := missed D (c j)
    have sub (j) : W j ⊆ missed G (c j) := filter_subset_filter _ sdiff_subset
    have large (j) (hj : j ∈ T) : D.card ≤ (W j).card + 5 := by
      have cover : D ⊆ W j ∪ D.filter (fun z => z.1 ∈ M j) := by
        intro z hz
        by_cases sh : z.2 = c j
        · exact mem_union_left _ (mem_filter.mpr ⟨hz,sh⟩)
        by_cases pt : z.1 ∈ M j
        · exact mem_union_right _ (mem_filter.mpr ⟨hz,pt⟩)
        obtain ⟨g,bad⟩ := mem_sdiff.mp hz
        have ok : z ∈ A j := mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨g,fun h => bad (mem_union_left _ h)⟩,pt,sh⟩
        exact (bad (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,ok⟩))).elim
      exact ((card_le_card cover).trans (card_union_le _ _)).trans (Nat.add_le_add_left (ends j) _)
    have dis : (↑T : Set J).PairwiseDisjoint W := by
      intro j hj k _ ne
      apply disjoint_left.mpr
      intro z hz hw
      have le := card_le_card (sub j)
      have := large j hj
      exact ne (priv j k (by omega) ((mem_filter.mp hz).2.symm.trans (mem_filter.mp hw).2))
    have cover : T.biUnion W ⊆ D := by
      intro z hz
      obtain ⟨j,_,h⟩ := mem_biUnion.mp hz
      exact (mem_filter.mp h).1
    have le := card_le_card cover
    rw [card_biUnion dis] at le
    have lim : (∑ _j ∈ T, (D.card - 5)) ≤ D.card :=
      (sum_le_sum (fun j hj => Nat.sub_le_iff_le_add.mpr (large j hj))).trans le
    rw [sum_const,smul_eq_mul] at lim
    obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < T.card)
    have cap := (card_le_card (sub j)).trans (P.shade j)
    have := large j hj
    rcases (by omega : T.card = 2 ∨ T.card = 3) with e|e <;> rw [e] at lim <;> omega
  obtain ⟨h,hi,ok⟩ := pick
  exact ⟨f,h,fun i x => (mem_filter.mp (safe i x)).2,row,diff,hi,ok⟩

end EFL13M33Three.Vacancy
