module
public import EFL13.M33Three.QuadNineGreedy
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 2600000
variable {F : Finset Line} {L : Line}

/-- A geometric sufficient condition with exterior triples allowed. -/
theorem Quad.sparse (S : Quad F L)
    (many : ∀ a ∈ L, 3 ≤ r F L a)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (supporting : ∀ M ∈ outer F L, ∀ x ∈ M, ∃ N ∈ Anc F L, x ∈ N) :
    Colorable F := by
  apply S.capacity
  intro e he
  obtain ⟨hl,hx,_⟩ := mem_E.mp (show (e.1,e.2) ∈ E F L from he)
  have left := left_budget S.g hl
  change _ ≤ (outside L).card at left
  rw [S.nine] at left
  have large := many _ hl
  have right := right_budget S.g hx
  rw [S.four] at right
  have cap : (thru (outer F L) e.2).card ≤ 1 := by
    apply card_le_one.mpr
    intro M m N n
    obtain ⟨i,x⟩ := mem_thru.mp m
    obtain ⟨j,y⟩ := mem_thru.mp n
    by_contra ne
    exact disjoint_left.mp (dis M i N j ne) x y
  rcases (thru (outer F L) e.2).eq_empty_or_nonempty with z|⟨M,hm⟩
  · rw [z,card_empty];omega
  · obtain ⟨i,x⟩ := mem_thru.mp hm
    obtain ⟨N,n,y⟩ := supporting M i _ x
    have pos : 0 < (thru (Anc F L) e.2).card := card_pos.mpr ⟨N,mem_thru.mpr ⟨n,y⟩⟩
    omega

theorem Quad.obstructions (S : Quad F L) (fail : ¬ Colorable F) :
    (outer F L).Nonempty ∧ ∃ e ∈ E F L, 5 ≤
      max (BKW.degL (E F L) e.1) (BKW.degR (E F L) e.2) + deg (outer F L) e.2 := by
  constructor
  · by_contra h
    exact fail (S.anchored (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)))
  · by_contra! h
    apply fail
    apply S.capacity
    intro e m
    have d := h e m
    unfold deg at d
    omega
end EFL13M33Three.QuadNine
