module
public import EFL13.NextDec10.Through28
public import EFL13.RankThree33
public import EFL13.OneQuadSixPairs
@[expose] public section

namespace EFLNextDec10
open Finset EFL13Geometry EFL13Completion

/-- Entries give total lines, pairs, triples, quads and five-point lines, in that order. -/
def lowPendingProfiles : List (Nat × Nat × Nat × Nat × Nat) :=
  [(29,8,20,0,1), (29,9,17,3,0),
   (30,9,19,2,0), (30,11,17,1,1),
   (31,9,21,1,0), (31,11,19,0,1), (31,12,16,3,0),
   (32,12,18,2,0), (32,14,16,1,1)]

def LowPending (Q : Family) : Prop :=
  (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ lowPendingProfiles

private theorem low_numeric {m p t q f : Nat} (lo : 29 ≤ m) (hi : m ≤ 32)
    (lines : p + t + q + f = m) (pairs : p + 3*t + 6*q + 10*f = 78)
    (few : (f = 0 ∧ q ≤ 3) ∨ (f = 1 ∧ q ≤ 1))
    (notTriples : ¬ (f = 0 ∧ q = 0))
    (not29OneQuad : ¬ (m = 29 ∧ f = 0 ∧ q = 1)) :
    (m,p,t,q,f) ∈ lowPendingProfiles := by
  simp only [lowPendingProfiles,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq]
  rcases few with ⟨rfl,q3⟩ | ⟨rfl,q1⟩ <;>
    interval_cases q <;> interval_cases m <;> simp_all <;> omega

/-- Every exact thirteen-point space with 29–32 lines is colourable or has
one of the nine explicit remaining line profiles. -/
theorem low_pending (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (cover : Covers Q) (lo : 29 ≤ Q.card) (hi : Q.card ≤ 32) :
    Colorable Q ∨ LowPending Q := by
  by_cases large : ∃ A ∈ Q, 6 ≤ A.card
  · exact Or.inl (longLine13 Q (by omega) size lin cover large)
  have cap (L : Line) (hl : L ∈ Q) : L.card ≤ 5 := by
    by_contra! h
    exact large ⟨L,hl,h⟩
  let f := count Q 5
  let q := count Q 4
  by_cases quadLarge : 5 ≤ q
  · exact Or.inl (EFLFiveAnchors.five_quads_colorable size lin quadLarge)
  have f3 : f ≤ 3 := EFLF3.three_fives_max Q lin
  by_cases sk : (f = 2 ∧ 3 ≤ q) ∨ (f = 3 ∧ 1 ≤ q)
  · exact Or.inl (EFLSK.skeleton_types_colour Q size lin cap sk)
  have few : Colorable Q ∨ ((f = 0 ∧ q ≤ 3) ∨ (f = 1 ∧ q ≤ 1)) := by
    by_cases f0 : f = 0
    · by_cases q4 : q = 4
      · exact Or.inl (EFLMixedLong.fourQuadsOnly size lin cap f0 q4)
      · exact Or.inr (Or.inl ⟨f0,by omega⟩)
    by_cases f1 : f = 1
    · by_cases q1 : q ≤ 1
      · exact Or.inr (Or.inr ⟨f1,q1⟩)
      have cases : q = 2 ∨ q = 3 ∨ q = 4 := by omega
      rcases cases with eq | eq | eq
      · exact Or.inl (EFLMixedLong.oneFive2 size lin cap f1 eq)
      · exact Or.inl (EFLMixedLong.oneFive3 size lin cap f1 eq)
      · exact Or.inl (EFLMixedLong.oneFive4 size lin cap f1 eq)
    by_cases f2 : f = 2
    · have cases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      rcases cases with eq | eq | eq
      · exact Or.inl (EFLF2Q0.f2q0_colorable size lin cap f2 eq)
      · exact Or.inl (EFLTwoFivesOneQuadAll.two_fives_one_quad Q size lin cap f2 eq)
      · exact Or.inl (EFLTwoFivesTwoQuads.two_fives_two_quads Q size lin cap f2 eq)
    exact Or.inl (EFLThreeFivesZeroQuad.three_fives_no_quad Q size lin cap (by omega) (by omega))
  rcases few with done | few
  · exact Or.inl done
  obtain ⟨lines,pairs⟩ := rank_five_counts size lin cover cap
  let p := count Q 2
  let t := count Q 3
  change p + t + q + f = Q.card at lines
  change p + 3*t + 6*q + 10*f = 78 at pairs
  have rank4 (f0 : f = 0) (L : Line) (hL : L ∈ Q) : L.card ≤ 4 := by
    have ub := cap L hL
    by_contra! h
    have pos : 0 < f := card_pos.mpr ⟨L,mem_filter.mpr ⟨hL,by omega⟩⟩
    omega
  by_cases onlyTriples : f = 0 ∧ q = 0
  · have rank3 (L : Line) (hL : L ∈ Q) : L.card ≤ 3 := by
      have ub := rank4 onlyTriples.1 L hL
      by_contra! h
      have pos : 0 < q := card_pos.mpr ⟨L,mem_filter.mpr ⟨hL,by omega⟩⟩
      have zero := onlyTriples.2
      omega
    exact Or.inl (EFL13M32Pairs.rank_three_eleven_pairs ⟨size,lin,cover⟩ rank3 (by omega))
  by_cases at29 : Q.card = 29 ∧ f = 0 ∧ q = 1
  · exact Or.inl (EFLOddLines.one_quad_six_pairs Q ⟨size,lin,cover⟩
      (rank4 at29.2.1) at29.2.2.le (by omega) (by omega))
  exact Or.inr (low_numeric lo hi lines pairs few onlyTriples at29)

end EFLNextDec10
