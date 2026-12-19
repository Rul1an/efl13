module
public import EFL13.M33Three.ReciprocalTwoBatchRaiseRows
@[expose] public section

namespace EFL13M33Three.QuadNine.Mono39
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {T : Family} {R : Rows4}

/-- Every eligible edge at a common uncovered point uses a different remaining row. -/
theorem missingStar (valid : ValidRows T R) (full : MaximalRows T R)
    {x : Fin 13} (hx : x ∈ firstNine) (I : Finset (Fin 4)) (Z : LL.Line)
    (miss : ∀ i ∈ I, x ∉ support (R i))
    (eligible : ∀ y ∈ Z, x ≠ y ∧ y ∈ firstNine ∧
      ({x,y} : LL.Line) ∈ net firstNine T ∧ ∃ i ∈ I, y ∉ support (R i)) :
    Z.card + I.card ≤ 4 := by
  have pick : ∀ y ∈ Z, ∃ j : Fin 4, ({x,y} : LL.Line) ∈ R j := by
    intro y hy
    obtain ⟨ne,inside,onNet,i,hi,off⟩ := eligible y hy
    by_contra! h
    obtain ⟨d,m,touch⟩ := full _ onNet (Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr inside⟩) (card_pair ne) h i
    apply touch
    apply disjoint_left.mpr
    intro w a b
    have supp : w ∈ support (R i) := mem_biUnion.mpr ⟨d,m,b⟩
    rcases mem_insert.mp a with e|e
    · exact miss i hi (e ▸ supp)
    exact off ((mem_singleton.mp e) ▸ supp)
  choose! f hit using pick
  have bound : Z.card ≤ ((univ : Finset (Fin 4)) \ I).card := by
    apply card_le_card_of_injOn f
    · intro y hy
      exact mem_sdiff.mpr ⟨mem_univ _,fun hi => miss _ hi
        (mem_biUnion.mpr ⟨_,hit y hy,by simp⟩)⟩
    intro y hy z hz eq
    have g : ({x,z} : LL.Line) ∈ R (f y) := eq.symm ▸ hit z hz
    by_contra ne
    have distinct : ({x,y} : LL.Line) ≠ {x,z} := by
      intro e
      have m : y ∈ ({x,z} : LL.Line) := e ▸ (by simp : y ∈ ({x,y} : LL.Line))
      exact (mem_insert.mp m).elim (eligible y hy).1.symm (fun h => ne (mem_singleton.mp h))
    exact disjoint_left.mp ((valid.rows _).apart _ (hit y hy) _ g distinct)
      (by simp : x ∈ ({x,y} : LL.Line)) (by simp)
  have part := card_sdiff_add_card_eq_card (subset_univ I)
  rw [card_univ,Fintype.card_fin] at part
  omega

theorem shortCovered (valid : ValidRows T R) (full : MaximalRows T R)
    {i : Fin 4} (small : (R i).card ≤ 2) :
    firstNine \ support (R i) ⊆ support T := by
  intro x member
  obtain ⟨hx,miss⟩ := mem_sdiff.mp member
  by_contra outside
  let Z := (firstNine \ support (R i)).erase x
  have bound : Z.card + ({i} : Finset (Fin 4)).card ≤ 4 := by
    apply missingStar valid full hx
    · simpa only [mem_singleton,forall_eq] using miss
    intro y h
    obtain ⟨ne,m⟩ := mem_erase.mp h
    obtain ⟨inside,off⟩ := mem_sdiff.mp m
    refine ⟨ne.symm,inside,?_,i,mem_singleton_self _,off⟩
    refine mem_union.mpr (.inr (mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr inside⟩,card_pair ne.symm⟩,?_⟩))
    intro L l sub
    exact outside (mem_biUnion.mpr ⟨L,l,sub (by simp)⟩)
  have low := le_card_sdiff (support (R i)) firstNine
  rw [show firstNine.card = 9 by decide +kernel,(valid.rows i).card] at low
  unfold Z at bound
  rw [card_erase_of_mem member,card_singleton] at bound
  omega

end EFL13M33Three.QuadNine.Mono39

namespace EFL13M33Three.QuadNine.Mono39
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {T : Family} {R : Rows4}

def degreeAt (T : Family) (x : Fin 13) := (T.filter (fun L => x ∈ L)).card

theorem degreeLimit (tri : ∀ L ∈ T, L.card = 3) (Y : LL.Line) :
    ∑ x ∈ Y, degreeAt T x ≤ 3 * T.card := by
  simp only [degreeAt,Finset.card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _L ∈ T, (3 : ℕ) := by
      apply sum_le_sum
      intro L m
      rw [← Finset.card_filter,← tri L m]
      exact card_le_card (fun _ h => (mem_filter.mp h).2)
    _ = _ := by simp [Nat.mul_comm]

theorem charge (tri : ∀ L ∈ T, L.card = 3) {Y D : LL.Line}
    (used : Y ⊆ support T) (sub : D ⊆ Y)
    (twice : ∀ x ∈ D, 2 ≤ degreeAt T x) :
    Y.card + D.card ≤ 3 * T.card := by
  have eq : Y.filter (fun x => x ∈ D) = D := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2,fun m => ⟨sub m,m⟩⟩
  have h : ∑ x ∈ Y, (1 + if x ∈ D then 1 else 0 : ℕ) ≤ ∑ x ∈ Y, degreeAt T x := by
    apply sum_le_sum
    intro x m
    split
    · exact twice x (by assumption)
    · obtain ⟨L,l,hx⟩ := mem_biUnion.mp (used m)
      exact card_pos.mpr ⟨L,mem_filter.mpr ⟨l,hx⟩⟩
  rw [sum_add_distrib,← Finset.card_filter,eq,sum_const,smul_eq_mul,mul_one] at h
  exact h.trans (degreeLimit tri Y)

theorem starCost (tri : ∀ L ∈ T, L.card = 3) (valid : ValidRows T R)
    (full : MaximalRows T R) {Y : LL.Line} {x : Fin 13} (m : x ∈ Y)
    (sub : Y ⊆ firstNine) (I : Finset (Fin 4))
    (miss : ∀ i ∈ I, x ∉ support (R i))
    (each : ∀ y ∈ Y, ∃ i ∈ I, y ∉ support (R i)) :
    Y.card + I.card ≤ 5 + 2 * degreeAt T x := by
  let A := T.filter (fun L => x ∈ L)
  let B := A.biUnion (fun L => L.erase x)
  have size : B.card ≤ 2 * degreeAt T x := by
    apply le_trans card_biUnion_le
    apply le_of_eq
    calc
      _ = ∑ _L ∈ A, (2 : ℕ) := by
        apply sum_congr rfl
        intro L l
        obtain ⟨h,hx⟩ := mem_filter.mp l
        rw [card_erase_of_mem hx,tri L h]
      _ = 2 * degreeAt T x := by simp [degreeAt,A,Nat.mul_comm]
  have h : (Y.erase x \ B).card + I.card ≤ 4 := by
    apply missingStar valid full (sub m) I _ miss
    intro y hy
    obtain ⟨inside,free⟩ := mem_sdiff.mp hy
    obtain ⟨ne,inY⟩ := mem_erase.mp inside
    have hx := sub m
    have hY := sub inY
    refine ⟨ne.symm,hY,?_,each y inY⟩
    refine mem_union.mpr (.inr (mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hY⟩,card_pair ne.symm⟩,?_⟩))
    intro L l both
    exact free (mem_biUnion.mpr ⟨L,mem_filter.mpr ⟨l,both (by simp)⟩,
      mem_erase.mpr ⟨ne,both (by simp)⟩⟩)
  have cap := le_card_sdiff B (Y.erase x)
  rw [card_erase_of_mem m] at cap
  omega

end EFL13M33Three.QuadNine.Mono39

namespace EFL13M33Three.QuadNine.Mono39
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {T : Family} {R : Rows4}

def gapSet (R : Rows4) (i : Fin 4) := firstNine \ support (R i)

theorem gapSize (valid : ValidRows T R) (i : Fin 4) :
    (gapSet R i).card = 9 - 2 * (R i).card := by
  have inside : support (R i) ⊆ firstNine := by
    intro x h
    obtain ⟨e,m,a⟩ := mem_biUnion.mp h
    exact (valid.rows i).inside e m a
  rw [gapSet,card_sdiff_of_subset inside,(valid.rows i).card,
    show firstNine.card = 9 by decide +kernel]

theorem rowFloor (tri : ∀ L ∈ T, L.card = 3) (few : T.card ≤ 4)
    (valid : ValidRows T R) (full : MaximalRows T R) (i : Fin 4) :
    2 ≤ (R i).card := by
  by_contra! h
  have n := gapSize valid i
  have used := shortCovered valid full (i:=i) (by omega)
  have both : ∀ x ∈ gapSet R i, 2 ≤ degreeAt T x := by
    intro x m
    have bound := starCost tri valid full m (show gapSet R i ⊆ firstNine from sdiff_subset)
      {i} (by simpa only [mem_singleton,forall_eq] using (mem_sdiff.mp m).2)
      (fun y a => ⟨i,mem_singleton_self _,(mem_sdiff.mp a).2⟩)
    rw [card_singleton] at bound
    omega
  have pay := charge tri (Y:=gapSet R i) used (Subset.refl _) both
  omega

theorem sameGap (tri : ∀ L ∈ T, L.card = 3) (few : T.card ≤ 3)
    (valid : ValidRows T R) (full : MaximalRows T R) {i j : Fin 4}
    (a : (R i).card = 2) (b : (R j).card = 2) : gapSet R i = gapSet R j := by
  have ca : (gapSet R i).card = 5 := by rw [gapSize valid,a]
  have cb : (gapSet R j).card = 5 := by rw [gapSize valid,b]
  by_contra diff
  have ne : i ≠ j := fun e => diff (congrArg (gapSet R) e)
  let Y := gapSet R i ∪ gapSet R j
  let D := gapSet R i ∩ gapSet R j
  have total : Y.card + D.card = 10 := by
    rw [show Y.card + D.card = _ from card_union_add_card_inter (gapSet R i) (gapSet R j),ca,cb]
  have big : 6 ≤ Y.card := by
    have small : gapSet R i ⊆ Y := subset_union_left
    have strict : gapSet R i ≠ Y := by
      intro eq
      have sub : gapSet R j ⊆ Y := subset_union_right
      rw [← eq] at sub
      exact diff (eq_of_subset_of_card_le sub (by omega)).symm
    have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨small,strict⟩)
    omega
  have used : Y ⊆ support T := union_subset
    (shortCovered valid full a.le) (shortCovered valid full b.le)
  have inc : D ⊆ Y := fun _ h => mem_union.mpr (.inl (mem_inter.mp h).1)
  have inside : Y ⊆ firstNine := union_subset sdiff_subset sdiff_subset
  have both : ∀ x ∈ D, 2 ≤ degreeAt T x := by
    intro x m
    obtain ⟨l,r⟩ := mem_inter.mp m
    have bound := starCost tri valid full (inc m) inside {i,j}
      (by
        intro k hk
        simp only [mem_insert,mem_singleton] at hk
        rcases hk with rfl|rfl
        · exact (mem_sdiff.mp l).2
        exact (mem_sdiff.mp r).2)
      (by
        intro y my
        rcases mem_union.mp my with u|v
        · exact ⟨i,by simp,(mem_sdiff.mp u).2⟩
        exact ⟨j,by simp,(mem_sdiff.mp v).2⟩)
    rw [card_pair ne] at bound
    omega
  have := charge tri used inc both
  omega

theorem atMostTwo (tri : ∀ L ∈ T, L.card = 3) (few : T.card ≤ 3)
    (valid : ValidRows T R) (full : MaximalRows T R) :
    (univ.filter fun i => (R i).card = 2).card ≤ 2 := by
  let I := univ.filter fun i => (R i).card = 2
  change I.card ≤ 2
  by_contra! h
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < I.card by omega)
  have a := (mem_filter.mp m).2
  have ca : (gapSet R i).card = 5 := by rw [gapSize valid,a]
  have both : ∀ x ∈ gapSet R i, 2 ≤ degreeAt T x := by
    intro x mx
    have bound := starCost tri valid full mx (show gapSet R i ⊆ firstNine from sdiff_subset) I
      (by
        intro j mj
        have eq := sameGap tri few valid full a (mem_filter.mp mj).2
        rw [eq] at mx
        exact (mem_sdiff.mp mx).2)
      (fun y my => ⟨i,m,(mem_sdiff.mp my).2⟩)
    omega
  have pay := charge tri (Y:=gapSet R i) (shortCovered valid full a.le) (Subset.refl _) both
  omega

end EFL13M33Three.QuadNine.Mono39
