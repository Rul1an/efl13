module
public import EFL13.M33Three.FiveExtraFinal
public import EFL13.M33Three.FiveExtraAffine

@[expose] public section
namespace EFL13M33Three.Vacancy
open LL Finset EFL13Completion

/-- A line of size five and otherwise pairs and triples. The total and
exterior triple counts have distinct roles. No catalogue hypothesis. -/
theorem exteriorFive {F : Finset Line} {L : Line}
    (size : ∀ M ∈ F, 2 ≤ M.card) (lin : EFL13Geometry.Linear F)
    (cov : EFL13Geometry.Covers F) (hl : L ∈ F) (five : L.card=5)
    (cap : ∀ M ∈ F, M ≠ L → M.card ≤ 3) (many : 8 ≤ EFL13Geometry.count F 3)
    (lo : 5 ≤ ((F.filter (fun M => Disjoint M L)).filter (fun M => M.card = 3)).card) :
    Colorable F := by
  have g : Space F := ⟨size,lin,cov⟩
  rcases Nat.lt_or_ge (outer F L).card 8 with h|h
  · exact fiveToSeven g hl five cap many lo (by omega)
  exact eightPlus ⟨g,hl,five,cap⟩ h

end EFL13M33Three.Vacancy
