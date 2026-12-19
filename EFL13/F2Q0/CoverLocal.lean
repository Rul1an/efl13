module
public import EFL13.F2Q0.CoverLayers
@[expose] public section

namespace EFLF2Q0
open Finset

def TicketConflict (p q : Ticket) : Prop :=
  (p.1 = q.1 ∧ p.2.1 = q.2.1) ∨
  (p.1 = q.1 ∧ p.2.2 = q.2.2) ∨
  (p.2.1 = q.2.1 ∧ p.2.2 = q.2.2)

theorem ticketConflict_comm (p q : Ticket) :
    TicketConflict p q ↔ TicketConflict q p := by
  simp only [TicketConflict, eq_comm (a := p.1), eq_comm (a := p.2.1), eq_comm (a := p.2.2)]

theorem latin_iff_no_conflict (T : Finset Ticket) :
    Latin T ↔ ∀ p ∈ T, ∀ q ∈ T, p ≠ q → ¬ TicketConflict p q := by
  unfold Latin TicketConflict
  constructor
  · intro h p hp q hq hne hconf
    obtain ⟨hr, hc⟩ := h p hp q hq hne
    rcases hconf with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
    · exact (hr a).1 b
    · exact (hr a).2 b
    · exact hc a b
  · intro h p hp q hq ne
    exact ⟨fun a => ⟨fun b => h p hp q hq ne (Or.inl ⟨a,b⟩),
      fun b => h p hp q hq ne (Or.inr (Or.inl ⟨a,b⟩))⟩,
      fun a b => h p hp q hq ne (Or.inr (Or.inr ⟨a,b⟩))⟩

theorem maximalLatin_iff_local (T : Finset Ticket) :
    MaximalLatin T ↔ Latin T ∧ ∀ p, ∃ q ∈ T, TicketConflict p q := by
  classical
  constructor
  · rintro ⟨hl, hm⟩
    refine ⟨hl, fun p => ?_⟩
    by_cases hp : p ∈ T
    · exact ⟨p,hp,Or.inl ⟨rfl,rfl⟩⟩
    by_contra h
    apply hm p hp
    apply (latin_iff_no_conflict _).mpr
    intro x hx y hy ne conflict
    rcases mem_insert.mp hx with xeq | xmem
    · subst x
      rcases mem_insert.mp hy with yeq | ymem
      · exact ne yeq.symm
      · exact h ⟨y,ymem,conflict⟩
    · rcases mem_insert.mp hy with yeq | ymem
      · subst y
        exact h ⟨x,xmem,(ticketConflict_comm _ _).mp conflict⟩
      · exact (latin_iff_no_conflict _).mp hl x xmem y ymem ne conflict
  · rintro ⟨hl,h⟩
    refine ⟨hl,fun p hp he => ?_⟩
    obtain ⟨q,hq,hc⟩ := h p
    have ne : p ≠ q := by rintro rfl; exact hp hq
    exact (latin_iff_no_conflict _).mp he p (mem_insert_self _ _) q
      (mem_insert_of_mem hq) ne hc

end EFLF2Q0
