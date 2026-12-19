module
public import EFL13.M33Three.FiveFlexKit
public import EFL13.M33Three.FiveExtraClosed

@[expose] public section

namespace EFL13M33Three.Vacancy.Flex
open Finset LL EFLOuter8 EFL13Completion
variable {F : Finset Line} {L : Line}

def Hit (F : Finset Line) (L : Line) :=
  ∃ M ∈ outer F L, ∃ N ∈ outer F L, M ≠ N ∧ ¬ Disjoint M N

theorem lightCase (D : Deck) (S : Sparse F L) (many : 8 ≤ EFL13Geometry.count F 3)
    (hit : Hit F L) (lo : 3 ≤ (light F L).card) : Colorable F := by
  by_cases four : (outer F L).card ≤ 4
  · exact fewHeavy D S many four hit lo
  exact exteriorFive S.g.size S.g.linear S.g.complete S.hl S.five S.cap many
    (show 5 ≤ (outer F L).card by omega)

theorem intersecting (D : Deck) (base : Last11) (S : Sparse F L)
    (many : 8 ≤ EFL13Geometry.count F 3) (hit : Hit F L) : Colorable F := by
  by_cases lo : 3 ≤ (light F L).card
  · exact lightCase D S many hit lo
  by_cases four : (outer F L).card ≤ 4
  case neg =>
    exact exteriorFive S.g.size S.g.linear S.g.complete S.hl S.five S.cap many
      (show 5 ≤ (outer F L).card by omega)
  obtain ⟨k,H,r,mem,lb,ub,eq⟩ := shortIndex S four hit
  have tab := base r mem lb ub
  rw [← eq] at tab
  obtain ⟨U,C,P⟩ := H.palette tab
  obtain ⟨M,m,N,n,ne,_⟩ := hit
  have two : 2 ≤ (outer F L).card := one_lt_card.mpr ⟨M,m,N,n,ne⟩
  apply S.lift P two
  have := splitLight F L
  exact Or.inl ⟨by omega,by omega⟩

def ApartSmall (F : Finset Line) (L : Line) : Prop :=
  (outer F L : Set Line).PairwiseDisjoint id ∧ EFL13Geometry.count F 3 < 12 + (outer F L).card

theorem reduceSmall (D : Deck) (base : Last11) (S : Sparse F L)
    (many : 8 ≤ EFL13Geometry.count F 3) : Colorable F ∨ ApartSmall F L := by
  by_cases hit : Hit F L
  · exact Or.inl (intersecting D base S many hit)
  have apart : (outer F L : Set Line).PairwiseDisjoint id := by
    intro M m N n ne
    exact of_not_not fun h => hit ⟨M,m,N,n,ne,h⟩
  rcases Nat.lt_or_ge (EFL13Geometry.count F 3) (12+(outer F L).card) with h|h
  · exact Or.inr ⟨apart,h⟩
  have eq : FiveFree.exterior F L = outer F L := by
    ext M
    simp [FiveFree.exterior,outer,Out,and_assoc,and_comm,and_left_comm]
  rw [← eq] at apart h
  exact Or.inl (FiveFree.matching S.g.linear S.g.size S.hl S.five S.cap apart h)

end EFL13M33Three.Vacancy.Flex
