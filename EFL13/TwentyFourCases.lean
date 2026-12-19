module
public import EFL13.ExactTwenty
public import EFL13.TwentyFourProfiles
public import EFL13.DisjointAnchors
public import EFL13.ExtraSkeletons
@[expose] public section

namespace EFL13Geometry
open Finset

theorem exact_at_twenty_four_of_profiles (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (hm : Q.card = 24)
    (twoFives : (∀ L ∈ Q, L.card ≤ 5) → count Q 2 = 4 → count Q 3 = 18 → count Q 4 = 0 →
      count Q 5 = 2 → (∀ A ∈ Q, ∀ B ∈ Q, A.card = 5 → B.card = 5 → (A ∩ B).Nonempty) →
      EFL13Completion.Colorable Q)
    (threeQuads : (∀ L ∈ Q, L.card ≤ 5) → count Q 2 = 5 → count Q 3 = 15 →
      count Q 4 = 3 → count Q 5 = 1 → EFL13Completion.Colorable Q)
    (fiveQuads : (∀ L ∈ Q, L.card ≤ 5) → count Q 2 = 8 → count Q 3 = 10 →
      count Q 4 = 5 → count Q 5 = 1 → EFL13Completion.Colorable Q) : EFL13Completion.Colorable Q := by
  by_cases big : ∃ L ∈ Q, 6 ≤ L.card
  · exact longLine13 Q (by omega) size linear cover big
  have cap (L) (hL : L ∈ Q) : L.card ≤ 5 := by
    by_contra h
    exact big ⟨L,hL,by omega⟩
  by_cases five : ∃ L ∈ Q, L.card = 5
  · by_cases sk : (count Q 5 = 2 ∧ 3 ≤ count Q 4) ∨ (count Q 5 = 3 ∧ 1 ≤ count Q 4)
    · exact EFLSK.skeleton_types_colour Q size linear cap sk
    by_cases anchor : certifiedAnchorShape (count Q 4) (count Q 5)
    · exact color_of_certified_anchor Q size linear cap anchor
    rcases low_cases Q size linear cover (fun _ => cap)
      (fun _ => five.imp (fun L ⟨h,c⟩ => ⟨h,c.ge⟩)) with done | residual
    · exact done
    obtain ⟨L,hl,c⟩ := five
    have pos : 0 < count Q 5 := card_pos.mpr ⟨L,mem_filter.mpr ⟨hl,c⟩⟩
    obtain ⟨lines,pairs⟩ := rank_five_counts size linear cover cap
    obtain ⟨p,t,q,f⟩ | ⟨p,t,q,f⟩ | ⟨p,t,q,f⟩ := last_three_at_twenty_four hm
      pos (EFLF3.three_fives_max Q linear) sk lines pairs (residual (by omega)) anchor
    · exact twoFives cap p t q f (fun _ a _ b fa fb =>
        fives_meet_below_twenty_seven ⟨size,linear,cover⟩ (by omega) a b fa fb)
    · exact threeQuads cap p t q f
    · exact fiveQuads cap p t q f
  · have rank (L) (hL : L ∈ Q) : L.card ≤ 4 := by
      have := cap L hL
      have ne : L.card ≠ 5 := fun e => five ⟨L,hL,e⟩
      omega
    obtain ⟨c,proper⟩ := EFLLowRank13.color_up_to_26 Q size linear rank (by omega)
    refine ⟨fun L => c L.val, ?_⟩
    intro L M ne meet
    obtain ⟨x,hx,hy⟩ := meet
    exact proper _ L.property _ M.property (fun e => ne (Subtype.ext e)) ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩

end EFL13Geometry
