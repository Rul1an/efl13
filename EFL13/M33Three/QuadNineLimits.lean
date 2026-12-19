module
public import EFL13.M33Three.QuadNineTall
public import EFL13.M33Three.QuadNineWide3
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family Linear Covers count)
set_option maxHeartbeats 2400000

def Bounded (Q : Family) : Prop :=
  ∀ L ∈ Q, L.card = 4 → Difficult Q L ∧ (outer Q L).card ≤ 7 ∧
    count Q 3 ≤ 16 + (outer Q L).card ∧ (LowAnchor Q L ∨ Hub Q L) ∧
    (19 ≤ count Q 3 → 4 ≤ (outer Q L).card)

theorem limits {Q : Family} (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (cov : Covers Q) (cap : ∀ M ∈ Q, M.card ≤ 5)
    (many : 8 ≤ count Q 3) (q : count Q 4 ≤ 1) (f : count Q 5 = 0) :
    Colorable Q ∨ Bounded Q := by
  by_cases col : Colorable Q
  · exact Or.inl col
  right
  intro L l four
  have rest (M) (m : M ∈ Q) (ne : M ≠ L) : M.card ≤ 3 := by
    have a : M.card ≠ 4 := by
      intro e
      have one : (Q.filter (fun N => N.card = 4)).card ≤ 1 := q
      exact ne (card_le_one.mp one M (mem_filter.mpr ⟨m,e⟩) L (mem_filter.mpr ⟨l,four⟩))
    have b : M.card ≠ 5 := by
      intro e
      have pos : 0 < count Q 5 := card_pos.mpr ⟨M,mem_filter.mpr ⟨m,e⟩⟩
      omega
    have := cap M m
    omega
  have S : Quad Q L := ⟨⟨sz,lin,cov⟩,l,four,rest,many⟩
  refine ⟨S.dichotomy.resolve_left col,?_,S.anchoredLimit,S.lanes col,?_⟩
  · exact le_of_not_gt (fun h => col (S.tall h))
  · intro hi
    exact ((S.corridor19 hi).resolve_left col).1
end EFL13M33Three.QuadNine
