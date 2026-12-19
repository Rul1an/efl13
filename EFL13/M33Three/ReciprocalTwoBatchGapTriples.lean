module
public import EFL13.M33Three.ReciprocalTwoBatchMissingStar
@[expose] public section
namespace EFL13M33Three.QuadNine.Mono39
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {T : Family} {R : Rows4}

theorem internalCap {Y : LL.Line} (tri : ∀ L ∈ T, L.card = 3) :
    (T.biUnion fun L => (L ∩ Y).powersetCard 2).card ≤
    T.card + 2 * (T.filter fun L => L ⊆ Y).card := by
  apply le_trans card_biUnion_le
  have cap (L : LL.Line) (m : L ∈ T) :
      ((L ∩ Y).powersetCard 2).card ≤ 1 + 2 * (if L ⊆ Y then 1 else 0) := by
    rw [card_powersetCard]
    split
    next sub => rw [inter_eq_left.mpr sub,tri L m]; decide
    next off =>
      have h : (L ∩ Y).card < L.card := by
        apply card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,?_⟩
        exact fun e => off (inter_eq_left.mp e)
      rw [tri L m] at h
      exact (Nat.choose_le_choose 2 (show (L ∩ Y).card ≤ 2 by omega)).trans (by decide)
  have h := sum_le_sum cap
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.card_filter,sum_const,smul_eq_mul,mul_one] at h
  exact h

theorem internalRow (valid : ValidRows T R) {Y : LL.Line} (five : Y.card = 5)
    (j : Fin 4) : ((R j).filter fun e => e ⊆ Y).card ≤ 2 := by
  let A := (R j).filter fun e => e ⊆ Y
  have row : Row Y A :=
    ⟨fun _ m => (mem_filter.mp m).2,
     fun _ m => (valid.rows j).size _ (mem_filter.mp m).1,
     fun _ m _ n => (valid.rows j).apart _ (mem_filter.mp m).1 _ (mem_filter.mp n).1⟩
  have sub : support A ⊆ Y := by
    intro x h
    obtain ⟨L,l,m⟩ := mem_biUnion.mp h
    exact row.inside L l m
  have h := card_le_card sub
  rw [row.card,five] at h
  change A.card ≤ 2
  omega

theorem twoInside (tri : ∀ L ∈ T, L.card = 3) (few : T.card ≤ 3)
    (valid : ValidRows T R) (full : MaximalRows T R) {i j : Fin 4}
    (ne : i ≠ j) (a : (R i).card = 2) (b : (R j).card = 2) :
    2 ≤ (T.filter fun L => L ⊆ gapSet R i).card := by
  let Y := gapSet R i
  have five : Y.card = 5 := by rw [show Y = gapSet R i from rfl,gapSize valid,a]
  have same : Y = gapSet R j := sameGap tri few valid full a b
  let I := (univ : Finset (Fin 4)) \ {i,j}
  have two : I.card = 2 := by
    unfold I
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair ne]
  let used := I.biUnion fun k => (R k).filter (fun e => e ⊆ Y)
  let blocked := T.biUnion fun L => (L ∩ Y).powersetCard 2
  have room : used.card ≤ 4 := by
    apply le_trans card_biUnion_le
    have h := sum_le_sum (s:=I) (fun k _ => internalRow valid five k)
    rw [sum_const,two,smul_eq_mul] at h
    exact h
  have cover : Y.powersetCard 2 ⊆ blocked ∪ used := by
    intro e he
    obtain ⟨inside,pair⟩ := mem_powersetCard.mp he
    have spare (k : Fin 4) (eq : Y = gapSet R k) (d : LL.Line) (m : d ∈ R k) :
        Disjoint e d := by
      apply disjoint_left.mpr
      intro x xe xd
      have h := inside xe
      rw [eq] at h
      exact (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨d,m,xd⟩)
    by_contra absent
    obtain ⟨free,fresh⟩ := not_or.mp (mt mem_union.mpr absent)
    have incl : e ⊆ firstNine := fun _ h => (mem_sdiff.mp (inside h)).1
    have onNet : e ∈ net firstNine T := by
      refine mem_union.mpr (.inr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨incl,pair⟩,?_⟩))
      exact fun L l sub => free (mem_biUnion.mpr ⟨L,l,mem_powersetCard.mpr
        ⟨subset_inter sub inside,pair⟩⟩)
    have unused (k : Fin 4) (m : e ∈ R k) : False := by
      have away (eq : Y = gapSet R k) : False := by
        have h := disjoint_self.mp (spare k eq e m)
        simp [h] at pair
      have outside : k ∈ I := mem_sdiff.mpr ⟨mem_univ _,by
        simp only [mem_insert,mem_singleton]
        rintro (rfl|rfl)
        · exact away rfl
        exact away same⟩
      exact fresh (mem_biUnion.mpr ⟨k,outside,mem_filter.mpr ⟨m,inside⟩⟩)
    obtain ⟨d,m,h⟩ := full e onNet incl pair unused i
    exact h (spare i rfl d m)
  have cost := (card_le_card cover).trans (card_union_le _ _)
  rw [card_powersetCard,five,show Nat.choose 5 2 = 10 by decide] at cost
  have limit : blocked.card ≤ T.card + 2 * (T.filter fun L => L ⊆ Y).card :=
    internalCap tri
  change 2 ≤ (T.filter fun L => L ⊆ Y).card
  omega

end EFL13M33Three.QuadNine.Mono39
