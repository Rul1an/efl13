module
public import EFL13.FourLong64
public import EFL13.TwoDeficit
@[expose] public section

namespace EFL4Long
open EFLFour Finset
open EFL13Geometry (Linear Covers count)
open EFLPairs.Exact13 (excess excess_count longLines)

private theorem cap_six (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 64) :
    ∀ L ∈ F, L.card ≤ 6 := by
  intro L hl
  have total := excess_count F size linear cover
  have term : excess L ≤ ∑ K ∈ F, excess K := single_le_sum (f := excess)
    (by intros; omega) hl
  by_contra! h
  have large := Nat.choose_le_choose 2 (show 7 ≤ L.card by omega)
  change 21 ≤ L.card.choose 2 at large
  change L.card.choose 2 - 1 ≤ ∑ K ∈ F, excess K at term
  omega

private theorem local_counts (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 64) :
    (count F 4 = 0 ∧ count F 5 = 0 ∧ count F 6 = 0) ∨
    count F 3 + count F 4 + count F 5 + count F 6 ≤ 4 := by
  have h := EFL13Geometry.listed F size linear cover
  rw [m] at h
  change EFL13Geometry.counts F ∈ EFL13Profiles.enumerate EFL13Profiles.costs 14 at h
  have profiles : EFL13Profiles.enumerate EFL13Profiles.costs 14 =
      [[0,0,0,1,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,0,0],
       [2,2,0,0,0,0,0,0,0,0,0],[7,0,0,0,0,0,0,0,0,0,0]] := by decide +kernel
  rw [profiles] at h
  simp only [EFL13Geometry.counts,List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq,and_true] at h
  rcases h with ⟨ht,hq,hf,hs,_⟩ | ⟨ht,hq,hf,hs,_⟩ |
    ⟨ht,hq,hf,hs,_⟩ | ⟨ht,hq,hf,hs,_⟩ <;> omega

private theorem no_length {F : Family} {L : Line} {k : ℕ}
    (empty : count F k = 0) (hl : L ∈ F) : L.card ≠ k := by
  intro eq
  have pos : 0 < (F.filter fun x => x.card = k).card := card_pos.mpr ⟨L,mem_filter.mpr ⟨hl,eq⟩⟩
  change (F.filter fun x => x.card = k).card = 0 at empty
  omega

/-- At deficit fourteen, the only case with more than four long lines is the
rank-three branch of seven triples. -/
theorem rank_three_or_at_most_four_64 (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 64) :
    (∀ L ∈ F, L.card ≤ 3) ∨ (longLines F).card ≤ 4 := by
  have cap := cap_six F size linear cover m
  rcases local_counts F size linear cover m with ⟨hq,hf,hs⟩ | hs
  · left
    intro L hl
    have := cap L hl
    have := no_length hq hl
    have := no_length hf hl
    have := no_length hs hl
    omega
  · right
    let T (k : ℕ) := F.filter fun L => L.card = k
    have sub : longLines F ⊆ T 3 ∪ T 4 ∪ T 5 ∪ T 6 := by
      intro L hl
      obtain ⟨hF,big⟩ := mem_filter.mp hl
      have upper := cap L hF
      rcases (show L.card = 3 ∨ L.card = 4 ∨ L.card = 5 ∨ L.card = 6 by omega)
        with a | b | c | d
      · simp [T,hF,a]
      · simp [T,hF,b]
      · simp [T,hF,c]
      · simp [T,hF,d]
    have bound := card_le_card sub
    have s34 := card_union_le (T 3) (T 4)
    have s345 := card_union_le (T 3 ∪ T 4) (T 5)
    have s3456 := card_union_le (T 3 ∪ T 4 ∪ T 5) (T 6)
    change (T 3).card + (T 4).card + (T 5).card + (T 6).card ≤ 4 at hs
    omega

#check @rank_three_or_at_most_four_64
end EFL4Long
