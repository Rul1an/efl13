module
public import EFL13.M33Three.QuadNineLimits
public import EFL13.M33Three.QuadNineLayer7
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13Geometry (count)
theorem Quad.window19 (S : Quad F L) (total : count F 3 = 19) :
    Colorable F ∨ ((outer F L).card ∈ ({4,5,6} : Finset ℕ) ∧ Crossing F L ∧
      (LowAnchor F L ∨ Hub F L)) := by
  rcases S.corridor19 (by omega) with done|⟨lo,_,cross,side⟩
  · exact Or.inl done
  by_cases high : 8 ≤ (outer F L).card
  · exact Or.inl (S.tall high)
  by_cases exact7 : (outer F L).card = 7
  · exact Or.inl (S.layer7 total exact7)
  refine Or.inr ⟨?_,cross,side⟩
  simp only [mem_insert,mem_singleton]
  omega

theorem Quad.remaining19 (S : Quad F L) (total : count F 3 = 19)
    (four : (outer F L).card = 4 → Colorable F)
    (five : (outer F L).card = 5 → Colorable F)
    (six : (outer F L).card = 6 → Colorable F) : Colorable F := by
  rcases S.window19 total with done|⟨rest,_,_⟩
  · exact done
  simp only [mem_insert,mem_singleton] at rest
  exact rest.elim four (fun h => h.elim five six)
end EFL13M33Three.QuadNine
