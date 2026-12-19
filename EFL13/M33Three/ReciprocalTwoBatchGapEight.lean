module
public import EFL13.M33Three.ReciprocalTwoBatchGapSeven
@[expose] public section
namespace EFL13M33Three.QuadNine.Mono39
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option autoImplicit false
set_option maxHeartbeats 4800000
variable {T : Family} {R : Rows4}

theorem internalSeven (tri : ∀ L ∈ T, L.card = 3) (few : T.card ≤ 6)
    (v : ValidRows T R) (full : MaximalRows T R) {i : Fin 4} (a : (R i).card = 1) :
    ∃ j, ∃ e ∈ R j, e ⊆ gapSet R i := by
  let Y := gapSet R i
  have n : Y.card = 7 := by unfold Y; rw [gapSize v,a]
  let blocked := T.biUnion fun L => (L ∩ Y).powersetCard 2
  have bound : blocked.card ≤ T.card + 2 * (T.filter fun L => L ⊆ Y).card := internalCap tri
  have lower : (Y.powersetCard 2).card = 21 := by rw [card_powersetCard,n]; decide
  have cap : blocked.card ≤ T.card + 2 * T.card := bound.trans (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left 2 (card_filter_le _ _)))
  obtain ⟨e,he,spare⟩ := Finset.not_subset.mp
    (show ¬ Y.powersetCard 2 ⊆ blocked from fun h => by have := card_le_card h; omega)
  obtain ⟨inside,pair⟩ := mem_powersetCard.mp he
  have incl : e ⊆ firstNine := inside.trans sdiff_subset
  have onNet : e ∈ net firstNine T := by
    refine mem_union.mpr (.inr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨incl,pair⟩,?_⟩))
    exact fun L l sub => spare (mem_biUnion.mpr ⟨L,l,mem_powersetCard.mpr
      ⟨subset_inter sub inside,pair⟩⟩)
  by_contra! no
  obtain ⟨d,m,touch⟩ := full e onNet incl pair (fun j u => no j e u inside) i
  exact touch (disjoint_left.mpr fun x xe xd =>
    (mem_sdiff.mp (inside xe)).2 (mem_biUnion.mpr ⟨d,m,xd⟩))

theorem otherLarge (tri : ∀ L ∈ T, L.card = 3) (few : T.card ≤ 6)
    (v : ValidRows T R) (full : MaximalRows T R) {i j : Fin 4} (a : (R i).card = 1)
    (ne : i ≠ j) (b : (R j).card ≤ 2) :
    (R j).card = 2 ∧ ∀ e ∈ R j, ¬ e ⊆ gapSet R i := by
  obtain ⟨p,hp⟩ := card_eq_one.mp a
  have hi : p ∈ R i := hp.symm ▸ mem_singleton_self p
  have fresh := disjoint_left.mp (v.apart i j ne) hi
  have size := (v.rows i).size p hi
  have sub : p ⊆ support (R j) := by
    intro x hx
    by_contra miss
    have q := nestedSix tri few v full a b
      (mem_sdiff.mpr ⟨(v.rows i).inside p hi hx,miss⟩ : x ∈ gapSet R j)
    exact (mem_sdiff.mp q).2 (mem_biUnion.mpr ⟨p,hi,hx⟩)
  have noSmall (A : Family) (inc : A ⊆ R j) (cards : A.card ≤ 1) (u : p ⊆ support A) : False := by
    have pos : 0 < A.card := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < p.card by omega)
      obtain ⟨d,m,_⟩ := mem_biUnion.mp (u hx)
      exact card_pos.mpr ⟨d,m⟩
    obtain ⟨d,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
    have hd := inc (mem_singleton_self d)
    have eq : p = d := eq_of_subset_of_card_le (by simp only [support,singleton_biUnion,id_eq] at u; exact u)
      (by rw [(v.rows j).size d hd,size])
    exact fresh (eq.symm ▸ hd)
  have eq : (R j).card = 2 := by
    by_contra h
    exact noSmall _ Subset.rfl (by omega) sub
  refine ⟨eq,?_⟩
  intro e m inside
  apply noSmall ((R j).erase e) (erase_subset _ _) (by rw [card_erase_of_mem m,eq])
  intro x hx
  obtain ⟨d,hd,xd⟩ := mem_biUnion.mp (sub hx)
  have diff : d ≠ e := by
    rintro rfl
    exact (mem_sdiff.mp (inside xd)).2 (mem_biUnion.mpr ⟨p,hi,hx⟩)
  exact mem_biUnion.mpr ⟨d,mem_erase.mpr ⟨diff,hd⟩,xd⟩

theorem maximalEight (tri : ∀ L ∈ T, L.card = 3) (few : T.card ≤ 6)
    (v : ValidRows T R) (full : MaximalRows T R) : 8 ≤ mass R := by
  by_contra! low
  obtain ⟨i,short⟩ : ∃ i, (R i).card ≤ 1 := by
    by_contra! h
    have b : (∑ _j : Fin 4, 2 : ℕ) ≤ mass R := sum_le_sum (fun j _ => h j)
    simp at b
    omega
  have a := (gapFloorSix tri few v full short).1
  obtain ⟨j,e,m,inside⟩ := internalSeven tri few v full a
  have ne : i ≠ j := by
    rintro rfl
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by rw [(v.rows i).size e m]; decide)
    exact (mem_sdiff.mp (inside hx)).2 (mem_biUnion.mpr ⟨e,m,hx⟩)
  have large : 3 ≤ (R j).card := by
    by_contra! h
    exact (otherLarge tri few v full a ne (by omega)).2 e m inside
  have bound : (∑ k : Fin 4, ((if k = i then 1 else 2) + (if k = j then 1 else 0))) ≤ mass R := by
    apply sum_le_sum
    intro k _
    by_cases c : k = i
    · subst k
      simp [ne,a]
    have two : 2 ≤ (R k).card := by
      by_contra! h
      have := (otherLarge tri few v full a (Ne.symm c) (by omega : (R k).card ≤ 2)).1
      omega
    by_cases d : k = j
    · subst k
      simpa [c] using large
    simpa [c,d] using two
  rw [sum_add_distrib] at bound
  have left : (∑ k : Fin 4, if k = i then 1 else 2 : ℕ) = 7 := by
    exact (show ∀ l : Fin 4, (∑ k : Fin 4, if k = l then 1 else 2 : ℕ) = 7 by decide +kernel) i
  simp [left] at bound
  omega
end EFL13M33Three.QuadNine.Mono39
