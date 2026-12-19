module
public import EFL13.AnchorCapacity
@[expose] public section

namespace EFL13Geometry
open Finset

private def pencil (Q : Family) (A : Line) (x : Fin 13) : Family :=
  (Q.erase A).filter (x ∈ ·)

private theorem pairwise_pencils {Q : Family} (linear : Linear Q)
    {A : Line} (ha : A ∈ Q) :
    (A : Set (Fin 13)).PairwiseDisjoint (pencil Q A) := by
  intro x hx y hy hxy
  apply disjoint_left.mpr
  intro L hLx hLy
  obtain ⟨hl, hxl⟩ := mem_filter.mp hLx
  have hyl := (mem_filter.mp hLy).2
  obtain ⟨hne, hL⟩ := mem_erase.mp hl
  have small := linear L hL A ha hne
  change x ∈ A at hx
  change y ∈ A at hy
  have hp : ({x,y} : Line) ⊆ L ∩ A := by simp [insert_subset_iff, hxl, hyl, hx, hy]
  have b := card_le_card hp
  simp [hxy] at b
  omega

private theorem pencil_union {Q : Family} (linear : Linear Q) (cover : Covers Q)
    {A : Line} (ha : A ∈ Q) {x : Fin 13} (hx : x ∈ A) :
    (pencil Q A x).biUnion (fun L => L.erase x) = univ \ A := by
  classical
    ext y
    simp only [mem_biUnion, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨L, hL, hyL⟩ hy
      obtain ⟨hl,hxl⟩ := mem_filter.mp hL
      obtain ⟨hyx,hyl⟩ := mem_erase.mp hyL
      have b := card_le_card (show ({y,x} : Line) ⊆ L ∩ A by
        simp [insert_subset_iff, hxl, hyl, hx, hy])
      have small := linear L (mem_erase.mp hl).2 A ha (mem_erase.mp hl).1
      simp [hyx] at b
      omega
    · intro hy
      obtain ⟨L, hL, hxl, hyl⟩ := cover x y (fun e => hy (e ▸ hx))
      have hne : L ≠ A := fun e => hy (e ▸ hyl)
      exact ⟨L, mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hL⟩,hxl⟩,
        mem_erase.mpr ⟨fun e => hy (e.symm ▸ hx),hyl⟩⟩

private theorem pencil_weight {Q : Family} (linear : Linear Q) (cover : Covers Q)
    {A : Line} (ha : A ∈ Q) (hA : A.card = 5) {x : Fin 13} (hx : x ∈ A) :
    ∑ L ∈ pencil Q A x, (L.card - 1) = 8 := by
  classical
  have disj : ((pencil Q A x : Family) : Set Line).PairwiseDisjoint (fun L => L.erase x) := by
    intro L hL M hM hne
    obtain ⟨hl,hxl⟩ := mem_filter.mp hL
    obtain ⟨hm,hxm⟩ := mem_filter.mp hM
    apply disjoint_left.mpr
    intro y hyL hyM
    obtain ⟨hyx,hyl⟩ := mem_erase.mp hyL
    have hym := (mem_erase.mp hyM).2
    have b := card_le_card (show ({y,x} : Line) ⊆ L ∩ M by
      simp [insert_subset_iff, hxl, hxm, hyl, hym])
    have small := linear L (mem_erase.mp hl).2 M (mem_erase.mp hm).2 hne
    simp [hyx] at b
    omega
  calc
    _ = ∑ L ∈ pencil Q A x, (L.erase x).card :=
      sum_congr rfl fun _ hL => (card_erase_of_mem (mem_filter.mp hL).2).symm
    _ = (univ \ A).card := by rw [← card_biUnion disj, pencil_union linear cover ha hx]
    _ = 8 := by simp [card_sdiff_of_subset (subset_univ A), hA]

private theorem large_pencil {Q : Family} (linear : Linear Q) (cover : Covers Q)
    {A L : Line} (ha : A ∈ Q) {x y : Fin 13} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : x ≠ y) (hL : L ∈ pencil Q A x) :
    L.card - 1 ≤ (pencil Q A y).card := by
  classical
  obtain ⟨hl,hxl⟩ := mem_filter.mp hL
  obtain ⟨hne,hLQ⟩ := mem_erase.mp hl
  have hyl : y ∉ L := by
    intro hyl
    have b := card_le_card (show ({x,y} : Line) ⊆ L ∩ A by
      simp [insert_subset_iff, hx, hy,hxl,hyl])
    have small := linear L hLQ A ha hne
    simp [hxy] at b
    omega
  have incl : L.erase x ⊆ (pencil Q A y).biUnion (fun M => L ∩ M) := by
    intro z hz
    obtain ⟨hzx,hzl⟩ := mem_erase.mp hz
    have hzA : z ∉ A := by
      intro hzA
      have b := card_le_card (show ({z,x} : Line) ⊆ L ∩ A by
        simp [insert_subset_iff,hx,hxl,hzA,hzl])
      have small := linear L hLQ A ha hne
      simp [hzx] at b
      omega
    obtain ⟨M, hM, hym, hzm⟩ := cover y z (fun e => hzA (e ▸ hy))
    exact mem_biUnion.mpr ⟨M, mem_filter.mpr ⟨mem_erase.mpr
      ⟨fun e => hzA (e ▸ hzm),hM⟩,hym⟩, mem_inter.mpr ⟨hzl,hzm⟩⟩
  have bound := (card_le_card incl).trans card_biUnion_le
  rw [card_erase_of_mem hxl] at bound
  refine bound.trans ?_
  rw [card_eq_sum_ones]
  exact sum_le_sum fun M hM => linear L hLQ M (mem_erase.mp (mem_filter.mp hM).1).2
    (fun e => hyl (e.symm ▸ (mem_filter.mp hM).2))

private def crossing (Q : Family) (A : Line) : Family :=
  A.biUnion (pencil Q A)

private theorem crossing_subset (Q : Family) (A : Line) : crossing Q A ⊆ Q.erase A :=
  fun _ hL => by
    obtain ⟨x, _, hx⟩ := mem_biUnion.mp hL
    exact (mem_filter.mp (show _ ∈ (Q.erase A).filter (x ∈ ·) from hx)).1

private theorem crossing_weight {Q : Family} (linear : Linear Q) (cover : Covers Q)
    {A : Line} (ha : A ∈ Q) (hA : A.card = 5) :
    ∑ L ∈ crossing Q A, (L.card - 1) = 40 := by
  rw [crossing, sum_biUnion (pairwise_pencils linear ha)]
  rw [sum_congr rfl fun _ hx => pencil_weight linear cover ha hA hx]
  simp [hA]

private theorem crossing_card {Q : Family} (linear : Linear Q) (cover : Covers Q)
    {A L : Line} (ha : A ∈ Q) (hA : A.card = 5) {x : Fin 13} (hx : x ∈ A)
    (hL : L ∈ pencil Q A x) (hL5 : L.card = 5) :
    16 + (pencil Q A x).card ≤ (crossing Q A).card := by
  rw [crossing, card_biUnion (pairwise_pencils linear ha), ← sum_erase_add _ _ hx]
  have b : ∑ _y ∈ A.erase x, 4 ≤ ∑ y ∈ A.erase x, (pencil Q A y).card :=
    sum_le_sum fun y hy => by
      obtain ⟨hne, hyA⟩ := mem_erase.mp hy
      have := large_pencil linear cover ha hx hyA hne.symm hL
      omega
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hx, hA] at b
  omega

private def additionalWeight (Q : Family) (A : Line) : ℕ :=
  ∑ L ∈ Q.erase A, (L.card - 1)

private theorem omitted_weight {Q : Family}
    (linear : Linear Q) (cover : Covers Q) {A : Line} (ha : A ∈ Q) (hA : A.card = 5)
    {L : Line} (hL : L ∈ Q.erase A) (hn : L ∉ crossing Q A) :
    40 + (L.card - 1) ≤ additionalWeight Q A := by
  have incl : insert L (crossing Q A) ⊆ Q.erase A :=
    insert_subset_iff.mpr ⟨hL, crossing_subset Q A⟩
  have b := sum_le_sum_of_subset incl (f := fun M => M.card - 1)
  rwa [sum_insert hn, crossing_weight linear cover ha hA, add_comm] at b

private theorem pencil_two {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q)
    {A L M : Line} (ha : A ∈ Q) (hA : A.card = 5) {x : Fin 13} (hx : x ∈ A)
    (hL : L ∈ pencil Q A x) (hM : M ∈ pencil Q A x) (hne : L ≠ M)
    (hL5 : L.card = 5) (hM5 : M.card = 5) :
    pencil Q A x = {L,M} := by
  have sub : ({L,M} : Family) ⊆ pencil Q A x := by simp [insert_subset_iff, hL,hM]
  apply le_antisymm ?_ sub
  intro N hN
  by_contra hn
  have bb := sum_le_sum_of_subset (f := fun K : Line => K.card - 1)
    (insert_subset_iff.mpr ⟨hN,sub⟩ : insert N ({L,M} : Family) ⊆ pencil Q A x)
  rw [sum_insert hn, sum_insert (by simpa using hne), sum_singleton, hL5,hM5,
    pencil_weight linear cover ha hA hx] at bb
  have := size N (mem_erase.mp (mem_filter.mp hN).1).2
  omega

private theorem pencil_card_two {Q : Family} (linear : Linear Q) (cover : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5)
    {A : Line} (ha : A ∈ Q) (hA : A.card = 5) {x : Fin 13} (hx : x ∈ A)
    (small : (pencil Q A x).card ≤ 2) :
    ∃ L M, L ∈ pencil Q A x ∧ M ∈ pencil Q A x ∧ L ≠ M ∧ L.card = 5 ∧ M.card = 5 := by
  have h := pencil_weight linear cover ha hA hx
  have b' : ∑ L ∈ pencil Q A x, (L.card - 1) ≤ ∑ _L ∈ pencil Q A x, 4 :=
    sum_le_sum fun L hL => by
      have := cap L (mem_erase.mp (mem_filter.mp hL).1).2
      omega
  have b : 8 ≤ (pencil Q A x).card * 4 := by
    simpa only [h, sum_const,nsmul_eq_mul, Nat.cast_id] using b'
  have eq : (pencil Q A x).card = 2 := by omega
  obtain ⟨L, M, hne, hpair⟩ := card_eq_two.mp eq
  have hL : L ∈ pencil Q A x := hpair ▸ mem_insert_self _ _
  have hM : M ∈ pencil Q A x := hpair ▸ mem_insert_of_mem (mem_singleton_self _)
  rw [hpair,sum_insert (by simpa using hne),sum_singleton] at h
  have hL5 := cap L (mem_erase.mp (mem_filter.mp hL).1).2
  have hM5 := cap M (mem_erase.mp (mem_filter.mp hM).1).2
  exact ⟨L,M,hL,hM,hne,by omega,by omega⟩

private theorem rank_weight {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 5) :
    ∑ L ∈ Q, (L.card - 1) = Q.card + count Q 3 + 2 * count Q 4 + 3 * count Q 5 := by
  classical
  have e : ∀ L ∈ Q, L.card - 1 = 1 + (if L.card = 3 then 1 else 0) +
      (if L.card = 4 then 2 else 0) + (if L.card = 5 then 3 else 0) := by
    intro L hL
    have lo := size L hL
    have hi := cap L hL
    interval_cases L.card <;> decide
  rw [sum_congr rfl e]
  simp [sum_add_distrib, ← sum_filter, count, mul_comm 2, mul_comm 3]

private theorem five_family {Q : Family} (h : 2 ≤ count Q 5) :
    ∃ A L, A ∈ Q ∧ A.card = 5 ∧ L ∈ Q.erase A ∧ L.card = 5 := by
  let S := Q.filter (fun K => K.card = 5)
  change 2 ≤ S.card at h
  obtain ⟨A,hA⟩ := card_pos.mp (by omega : 0 < S.card)
  have := card_erase_of_mem hA
  obtain ⟨L,hL⟩ := card_pos.mp (by omega : 0 < (S.erase A).card)
  exact ⟨A,L,(mem_filter.mp hA).1,(mem_filter.mp hA).2,
    mem_erase.mpr ⟨(mem_erase.mp hL).1,(mem_filter.mp (mem_erase.mp hL).2).1⟩,
    (mem_filter.mp (mem_erase.mp hL).2).2⟩

private theorem three_fives {Q : Family} {A L M : Line} (hA : A ∈ Q) (hA5 : A.card = 5)
    (hL : L ∈ Q.erase A) (hL5 : L.card = 5) (hM : M ∈ Q.erase A) (hM5 : M.card = 5)
    (hne : L ≠ M) : 3 ≤ count Q 5 := by
  have sub : ({A,L,M} : Family) ⊆ Q.filter (fun K => K.card = 5) := by
    simp [insert_subset_iff,hA,hA5,(mem_erase.mp hL).2,hL5,(mem_erase.mp hM).2,hM5]
  have b := card_le_card sub
  simpa [count, (mem_erase.mp hL).1.symm, (mem_erase.mp hM).1.symm, hne] using b

/-- Two sparse profiles fail the size-four block test. -/
theorem exclude_two_five_profiles {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (hf : count Q 5 = 2)
    (hp : (Q.card = 19 ∧ count Q 3 = 13 ∧ count Q 4 = 3) ∨
          (Q.card = 20 ∧ count Q 3 = 15 ∧ count Q 4 = 2)) : False := by
  classical
  obtain ⟨A,L,ha,hA,hL,hL5⟩ := five_family (by omega : 2 ≤ count Q 5)
  have erase_card := card_erase_of_mem ha
  have hw := rank_weight size cap
  rw [← sum_erase_add _ _ ha,hA] at hw
  change additionalWeight Q A + (5-1) = _ at hw
  have H := crossing_weight linear cover ha hA
  have hm : L ∈ crossing Q A := by
    by_contra hn
    have b := omitted_weight linear cover ha hA hL hn
    rw [hL5] at b
    omega
  obtain ⟨x,hx,hLx⟩ := mem_biUnion.mp hm
  have own : 3 ≤ (pencil Q A x).card := by
    by_contra! h
    obtain ⟨B,C,hB,hC,hne,hB5,hC5⟩ := pencil_card_two linear cover cap ha hA hx (by omega)
    have b := three_fives ha hA (mem_filter.mp hB).1 hB5 (mem_filter.mp hC).1 hC5 hne
    omega
  have b := crossing_card linear cover ha hA hx hLx hL5
  have sub := crossing_subset Q A
  have le := card_le_card sub
  have eq : (crossing Q A).card = (Q.erase A).card := by omega
  rw [eq_of_subset_of_card_le sub (by omega)] at H
  change additionalWeight Q A = 40 at H
  omega

/-- In the third sparse profile, the two additional fives compete for the five pencils. -/
theorem exclude_three_five_profile {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (hm : Q.card = 20) (ht : count Q 3 = 13) (hq : count Q 4 = 1)
    (hf : count Q 5 = 3) : False := by
  classical
  obtain ⟨A,L,ha,hA,hL,hL5⟩ := five_family (by omega : 2 ≤ count Q 5)
  have he : count (Q.erase A) 5 = 2 := by
    have e : (Q.erase A).filter (fun K => K.card = 5) =
        (Q.filter (fun K => K.card = 5)).erase A := by
      ext K
      simp only [mem_filter,mem_erase]
      tauto
    rw [count,e,card_erase_of_mem (mem_filter.mpr ⟨ha,hA⟩)]
    change count Q 5 - 1 = 2
    omega
  obtain ⟨B,C,hB,hB5,hC',hC5⟩ := five_family (by omega : 2 ≤ count (Q.erase A) 5)
  obtain ⟨hne,hC⟩ := mem_erase.mp hC'
  have weight := rank_weight size cap
  rw [← sum_erase_add _ _ ha,hA] at weight
  change additionalWeight Q A + (5-1) = _ at weight
  have all_cross : Q.erase A ⊆ crossing Q A := by
    intro K hK
    by_contra hn
    have b := omitted_weight linear cover ha hA hK hn
    have lo := size K (mem_erase.mp hK).2
    omega
  obtain ⟨x,hx,hBx⟩ := mem_biUnion.mp (all_cross hB)
  obtain ⟨y,hy,hCy⟩ := mem_biUnion.mp (all_cross hC)
  have le : (crossing Q A).card ≤ 19 := by
    have b := card_le_card (crossing_subset Q A)
    rw [card_erase_of_mem ha, hm] at b
    exact b
  have hxy : x = y := by
    by_contra hn
    have b : ∑ _z ∈ A, 4 ≤ ∑ z ∈ A, (pencil Q A z).card := sum_le_sum fun z hz => by
      by_cases e : z = x
      · subst z
        have := large_pencil linear cover ha hy hx (Ne.symm hn) hCy
        omega
      · have := large_pencil linear cover ha hx hz (Ne.symm e) hBx
        omega
    rw [← card_biUnion (pairwise_pencils linear ha), ← crossing, sum_const, nsmul_eq_mul,
      Nat.cast_id, hA] at b
    omega
  subst y
  have two := pencil_two size linear cover ha hA hx hBx hCy hne.symm hB5 hC5
  obtain ⟨D,hD⟩ := card_pos.mp (show 0 < (Q.filter (fun K => K.card = 4)).card from by
    change 0 < count Q 4
    omega)
  obtain ⟨hDQ,hD4⟩ := mem_filter.mp hD
  have hDA : D ≠ A := fun e => by rw [e,hA] at hD4; omega
  obtain ⟨z,hz,hDz⟩ := mem_biUnion.mp (all_cross (mem_erase.mpr ⟨hDA,hDQ⟩))
  have hz' : z ≠ x := by
    intro e
    subst z
    rw [two,mem_insert,mem_singleton] at hDz
    rcases hDz with e | e
    · rw [e,hB5] at hD4; omega
    · rw [e,hC5] at hD4; omega
  have b := large_pencil linear cover ha hz hx hz' hDz
  rw [two,card_insert_of_notMem (by simpa using hne.symm),card_singleton,hD4] at b
  omega


end EFL13Geometry
