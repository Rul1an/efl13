module
public import EFL13.M33Three.QuadNineDozen
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13Geometry (Family Linear Covers count)
def Crossing (Q : Family) (L : Line) :=
  ∃ M ∈ outer Q L, ∃ N ∈ outer Q L, M ≠ N ∧ ¬Disjoint M N

def Difficult (Q : Family) (L : Line) :=
  (outer Q L).Nonempty ∧
  (∃ e ∈ E Q L, 2*r Q L e.1 < 5 + deg (outer Q L) e.2 ∨
    max 1 (deg (Anc Q L) e.2) < deg (outer Q L) e.2) ∧
  (Crossing Q L ∨ (count Q 3 ≤ 14 ∧ (Anc Q L).card ≤ 11 ∧
    ∃ a ∈ L, r Q L a ≤ 2))

theorem Quad.dichotomy (S : Quad F L) : Colorable F ∨ Difficult F L := by
  by_cases col : Colorable F
  · exact Or.inl col
  right
  refine ⟨(S.obstructions col).1,?_,?_⟩
  · by_contra! h
    apply col
    apply S.relaxed
    intro e m
    exact h e m
  · by_cases c : Crossing F L
    · exact Or.inl c
    have d : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N := by
      intro M m N n ne
      by_contra bad
      exact c ⟨M,m,N,n,ne,bad⟩
    right
    refine ⟨?_,?_,?_⟩
    · by_contra! h
      exact col (S.fifteen d h)
    · by_contra! h
      exact col (S.dozen d h)
    · by_contra! h
      exact col (S.disjointOuter h d)

def Needed (Q : Family) :=
  8 ≤ count Q 3 → count Q 4 = 1 → count Q 5 = 0 →
    ∀ L ∈ Q, L.card = 4 → Difficult Q L

theorem narrow {Q : Family} (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (cov : Covers Q) (cap : ∀ M ∈ Q, M.card ≤ 5) : Colorable Q ∨ Needed Q := by
  by_cases col : Colorable Q
  · exact Or.inl col
  right
  intro many q f L l four
  have rest (M) (m : M ∈ Q) (ne : M ≠ L) : M.card ≤ 3 := by
    have a : M.card ≠ 4 := by
      intro e
      have one : (Q.filter (fun N => N.card = 4)).card ≤ 1 := q.le
      exact ne (card_le_one.mp one M (mem_filter.mpr ⟨m,e⟩) L (mem_filter.mpr ⟨l,four⟩))
    have b : M.card ≠ 5 := by
      intro e
      have pos : 0 < count Q 5 := card_pos.mpr ⟨M,mem_filter.mpr ⟨m,e⟩⟩
      omega
    have := cap M m
    omega
  have S : Quad Q L := ⟨⟨sz,lin,cov⟩,l,four,rest,many⟩
  exact S.dichotomy.resolve_left col
end EFL13M33Three.QuadNine
