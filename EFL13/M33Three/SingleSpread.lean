module
public import EFL13.M33Three.TwoLow
public import EFL13.M33Three.ThreeLists
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Single
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q S : Family} {x y : Fin 13} {c : Line → Fin 6}

theorem all_colours (ok : Six S) (many : 6 ≤ S.card) :
    ∃ c, Paint S c ∧ ∀ i, ∃ T ∈ S, c T = i := by
  have grow (n : ℕ) (hn : n ≤ 6) : ∃ c, Paint S c ∧ n ≤ (S.image c).card := by
    induction n with
    | zero =>
      obtain ⟨f,h⟩ := ok
      exact ⟨f,h,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨f,h,le⟩ := ih (by omega)
      by_cases good : n+1 ≤ (S.image f).card
      · exact ⟨f,h,good⟩
      have fail : ¬Set.InjOn f ↑S := fun inj => by
        have := card_image_iff.mpr inj
        omega
      unfold Set.InjOn at fail
      push Not at fail
      obtain ⟨A,ha,B,hb,same,ab⟩ := fail
      obtain ⟨i,_,fresh⟩ := exists_mem_notMem_of_card_lt_card
        (show (S.image f).card < (univ : Finset (Fin 6)).card by rw [card_univ,Fintype.card_fin]; omega)
      let g := fun T => if T = A then i else f T
      refine ⟨g,?_,?_⟩
      · intro T ht U hu ne hit
        have miss (D) (hd : D ∈ S) : f D ≠ i := fun e => fresh (mem_image.mpr ⟨D,hd,e⟩)
        by_cases ta : T = A
        · subst T; simpa [g,Ne.symm ne] using (miss U hu).symm
        by_cases ua : U = A
        · subst U; simpa [g,ta] using miss T ht
        simpa [g,ta,ua] using h T ht U hu ne hit
      have inc : insert i (S.image f) ⊆ S.image g := by
        intro j hj
        rcases mem_insert.mp hj with rfl|old
        · exact mem_image.mpr ⟨A,ha,by simp [g]⟩
        obtain ⟨T,ht,rfl⟩ := mem_image.mp old
        by_cases ta : T = A
        · subst T
          exact mem_image.mpr ⟨B,hb,by simp [g,Ne.symm ab,same]⟩
        exact mem_image.mpr ⟨T,ht,by simp [g,ta]⟩
      have := card_le_card inc
      rw [card_insert_of_notMem fresh] at this
      omega
  obtain ⟨f,paint,big⟩ := grow 6 le_rfl
  have eq := eq_of_subset_of_card_le (subset_univ (S.image f)) (by simpa using big)
  exact ⟨f,paint,fun i => mem_image.mp (eq.symm ▸ mem_univ i : i ∈ S.image f)⟩

def choices (Q : Family) (x : Fin 13) (c : Line → Fin 6) (y : Fin 13) :=
  (EFLFan.used (tri Q) c x ∪ EFLFan.used (tri Q) c y)ᶜ

theorem spread (t : count Q 3 = 13) (dx : degree Q x = 1)
    (all : ∀ i, ∃ T ∈ tri Q, c T = i) {Y : Line} (ten : Y.card = 10) :
    3 ≤ (Y.biUnion (choices Q x c)).card := by
  let X := EFLFan.used (tri Q) c x
  have one : X.card ≤ 1 := card_image_le.trans dx.le
  let D := (X ∪ Y.biUnion (choices Q x c))ᶜ
  let f (i) := (tri Q).filter fun T => c T = i
  have big (i) (hi : i ∈ D) : 4 ≤ (f i).card := by
    have le : Y ⊆ (f i).biUnion id := by
      intro y hy
      have hit : i ∈ EFLFan.used (tri Q) c y := by
        by_contra miss
        have outside := mem_compl.mp hi
        have hx : i ∉ X := fun h => outside (mem_union_left _ h)
        exact outside (mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_compl.mpr
          (fun h => (mem_union.mp h).elim hx miss)⟩))
      obtain ⟨T,ht,eq⟩ := mem_image.mp hit
      obtain ⟨st,yt⟩ := mem_filter.mp ht
      exact mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨st,eq⟩,yt⟩
    have n := (card_le_card le).trans card_biUnion_le
    have three (T) (ht : T ∈ f i) : (id T).card = 3 :=
      (mem_filter.mp (mem_filter.mp ht).1).2
    rw [sum_congr rfl three,sum_const,smul_eq_mul] at n
    omega
  have bound (i) (_ : i ∈ univ) : 1 + 3 * (if i ∈ D then 1 else 0) ≤ (f i).card := by
    obtain ⟨T,ht,eq⟩ := all i
    have : 0 < (f i).card := card_pos.mpr ⟨T,mem_filter.mpr ⟨ht,eq⟩⟩
    split
    · exact big i (by assumption)
    omega
  have total : ∑ i, (f i).card = 13 := by
    unfold f
    simp only [card_filter]
    rw [sum_comm]
    simpa using (show (tri Q).card = 13 from t)
  have n := sum_le_sum bound
  rw [total,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← mul_sum,
    ← card_filter,filter_mem_eq_inter,univ_inter] at n
  have nd : D.card = 6 - (X ∪ Y.biUnion (choices Q x c)).card := by
    rw [show D = _ from rfl,card_compl,Fintype.card_fin]
  have := card_union_le X (Y.biUnion (choices Q x c))
  omega
end EFL13M33Three.Outside.Regular.Single
