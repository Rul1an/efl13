module
public import EFL13.M33Three.QuadSaturatedScore
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset

/-- At the nine-triple boundary, the low-degree exception forces six single-exterior
triples and three double-exterior triples meeting every outside point exactly once. -/
theorem nine_matching_geometry {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 9 ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p ≤ 3)
    (small : ∀ p ∈ (A ∪ B)ᶜ, degree Q p ≤ 2) :
    let O := (A ∪ B)ᶜ
    tri Q = layer Q O 1 ∪ layer Q O 2 ∧ (layer Q O 1).card = 6 ∧
      (layer Q O 2).card = 3 ∧ ∀ p ∈ O,
        hits (layer Q O 1) p = 1 ∧ hits (layer Q O 2) p = 1 := by
  let O := (A ∪ B)ᶜ
  obtain ⟨_,empty,flat⟩ := saturated_scores 3 lin ha hb a b meet many low
  obtain ⟨positive,_,_,six⟩ := layer_facts lin ha hb a b meet
  change O.card = 6 at six
  have partition : tri Q = layer Q O 1 ∪ layer Q O 2 := by
    ext T
    constructor
    · intro ht
      have lo : 1 ≤ (O ∩ T).card := positive T ht
      have hi := (card_le_card (inter_subset_right : O ∩ T ⊆ T)).trans (mem_filter.mp ht).2.le
      by_cases one : (O ∩ T).card = 1
      · exact mem_union_left _ (mem_filter.mpr ⟨ht,one⟩)
      have ne : (O ∩ T).card ≠ 3 := by
        intro eq
        have h : T ∈ layer Q O 3 := mem_filter.mpr ⟨ht,eq⟩
        exact notMem_empty T (empty ▸ h)
      exact mem_union_right _ (mem_filter.mpr ⟨ht,by omega⟩)
    · intro h
      exact (mem_union.mp h).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
  have both (p) (hp : p ∈ O) : hits (layer Q O 1) p = 1 ∧ hits (layer Q O 2) p = 1 := by
    have d := small p hp
    have score : degree Q p + hits (layer Q O 1) p = 3 := flat p hp
    have le : hits (layer Q O 1) p ≤ degree Q p :=
      card_le_card (fun L hl => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hl).1).1,(mem_filter.mp hl).2⟩)
    have parts : degree Q p = hits (layer Q O 1) p + hits (layer Q O 2) p := by
      unfold degree hits
      rw [partition,filter_union,card_union_of_disjoint]
      apply disjoint_left.mpr
      intro T h j
      have h1 := (mem_filter.mp (mem_filter.mp h).1).2
      have h2 := (mem_filter.mp (mem_filter.mp j).1).2
      omega
    omega
  have total (j : Nat) (one : ∀ p ∈ O, hits (layer Q O j) p = 1) :
      6 = (layer Q O j).card * j := by
    have eq := layer_sum Q O j
    rw [sum_congr rfl one,sum_const,smul_eq_mul,six] at eq
    simpa using eq
  have h1 := total 1 (fun p hp => (both p hp).1)
  have h2 := total 2 (fun p hp => (both p hp).2)
  have c1 : (layer Q O 1).card = 6 := by omega
  have c2 : (layer Q O 2).card = 3 := by omega
  exact ⟨partition,c1,c2,both⟩

end EFL13M33Three.Outside
