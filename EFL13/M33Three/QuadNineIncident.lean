module
public import EFL13.M33Three.QuadNineNextFinish
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13Geometry (Family Linear count)
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 2400000
variable {Q : Family} {L : Line}

/-- No pair completion or outside-triple data needed at the interface. -/
theorem incidentBound
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 15 ≤ (Q.filter (fun M => M.card = 3 ∧ ¬Disjoint M L)).card)
    (upper : count Q 3 ≤ 19) : Colorable Q := by
  let I := Q.filter (fun M => M.card = 3 ∧ ¬Disjoint M L)
  have dis : Disjoint I (outer Q L) := by
    refine disjoint_left.mpr fun M h g => ?_
    exact (mem_filter.mp h).2.2 (mem_filter.mp (mem_filter.mp g).1).2
  have sub : I ∪ outer Q L ⊆ Q.filter (fun M => M.card = 3) := by
    intro M h
    rcases mem_union.mp h with i|u
    · exact mem_filter.mpr ⟨(mem_filter.mp i).1,(mem_filter.mp i).2.1⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp u).1).1,(mem_filter.mp u).2⟩
  have n : (I ∪ outer Q L).card ≤ count Q 3 := card_le_card sub
  rw [card_union_of_disjoint dis] at n
  change 15 ≤ I.card at many
  exact fifteenIncident sz lin hl four cap (by omega) (by omega) upper

/-- All remaining choices of t and s, without overlap in the row sizes. -/
theorem Quad.residualRows (S : Quad Q L) (lo : 17 ≤ count Q 3) (hi : count Q 3 ≤ 19)
    (fail : ¬Colorable Q) :
    ((count Q 3 = 17 ∧ 3 ≤ (outer Q L).card ∧ (outer Q L).card ≤ 7) ∨
     (count Q 3 = 18 ∧ 4 ≤ (outer Q L).card ∧ (outer Q L).card ≤ 7) ∨
     (count Q 3 = 19 ∧ 5 ≤ (outer Q L).card ∧ (outer Q L).card ≤ 6)) ∧
     10 ≤ (Anc Q L).card ∧ (Anc Q L).card ≤ 14 ∧ Crossing Q L ∧ (LowAnchor Q L ∨ Hub Q L) := by
  obtain ⟨h,a,b,c,d⟩ := (S.remainingMedium lo hi).resolve_left fail
  have := S.tally
  exact ⟨by omega,by omega,by omega,c,d⟩
end EFL13M33Three.QuadNine
