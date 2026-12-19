module
public import EFL13.LowEndpoints
public import EFL13.VijfZesQuads19
public import EFL13.VijfZevenQuads20
public import EFL13.LongLines
public import EFL13.LowRank13
public import EFL13.SkTypesMain
public import EFL13.F3Fives
@[expose] public section

namespace EFL13Geometry
open Finset

/-- All exact linear spaces with up to twenty lines on thirteen points admit
a 13-colouring. No irreducibility, catalogue membership or rank assumption. -/
theorem exact_at_most_twenty (Q : Family) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (hm : Q.card ≤ 20) : EFL13Completion.Colorable Q := by
  by_cases big : ∃ L ∈ Q, 6 ≤ L.card
  · exact longLine13 Q (by omega) size linear cover big
  have cap (L) (hL : L ∈ Q) : L.card ≤ 5 := by
    by_contra h
    exact big ⟨L,hL,by omega⟩
  by_cases five : ∃ L ∈ Q, L.card = 5
  · by_cases sk : (count Q 5 = 2 ∧ 3 ≤ count Q 4) ∨ (count Q 5 = 3 ∧ 1 ≤ count Q 4)
    · exact EFLSK.skeleton_types_colour Q size linear cap sk
    rcases low_cases Q size linear cover (fun _ => cap)
      (fun _ => five.imp (fun L ⟨h,c⟩ => ⟨h,c.ge⟩)) with done | residual
    · exact done
    obtain ⟨L,hl,c⟩ := five
    have pos : 0 < count Q 5 := card_pos.mpr ⟨L,mem_filter.mpr ⟨hl,c⟩⟩
    obtain ⟨lines,pairs⟩ := rank_five_counts size linear cover cap
    obtain ⟨_,p,t,q,f⟩ | ⟨_,p,t,q,f⟩ := last_two_low_signatures (by omega : Q.card ≤ 20)
      pos (EFLF3.three_fives_max Q linear) sk lines pairs (residual (by omega))
    · exact m19_p2_t10_q6_f1_colorable size linear cover cap p t q f
    · exact m20_p5_t7_q7_f1_colorable size linear cover cap p t q f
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
