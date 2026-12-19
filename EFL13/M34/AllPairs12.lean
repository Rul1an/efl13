module
public import EFL13.M34.SpokeClosure
public import EFL13.M34Low.AllLow
@[expose] public section

namespace EFLM34NF
open Finset EFL13Geometry

/-- An exact linear space with twelve pair lines and twenty-two triples has a 13-colouring. -/
theorem pairs12_triples22 (Q : Family) (g : EFLLeeg15.Lineair Q)
    (rk : ∀ L ∈ Q, L.card ≤ 3) (p12 : count Q 2 = 12) (t22 : count Q 3 = 22) :
    EFL13Completion.Colorable Q := by
  rcases upper_or_low Q g rk p12 t22 with done | low
  · exact done
  have empty (k : Nat) (lt : 3 < k) : count Q k = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro L l
    obtain ⟨hl,sz⟩ := mem_filter.mp l
    have := rk L hl
    omega
  exact EFLM34Low.m34_p12_t22_q0_f0_low_pair_degree_colorable Q g.size g.linear g.cover
    (fun L l => (rk L l).trans (by decide)) p12 t22 (empty 4 (by decide)) (empty 5 (by decide)) low

theorem profile34 (Q : Family) (g : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (p12 : count Q 2 = 12) (t22 : count Q 3 = 22)
    (q0 : count Q 4 = 0) (f0 : count Q 5 = 0) : EFL13Completion.Colorable Q := by
  apply pairs12_triples22 Q g _ p12 t22
  intro L l
  have hi := cap L l
  have absent (k : Nat) (zero : count Q k = 0) : L.card ≠ k := fun eq => by
    have pos : 0 < count Q k := card_pos.mpr ⟨L,mem_filter.mpr ⟨l,eq⟩⟩
    omega
  have := absent 4 q0
  have := absent 5 f0
  omega

end EFLM34NF
