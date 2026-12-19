module
public import EFL13.SixAssembly
public import EFL13.SixCoverage
@[expose] public section

namespace EFL66
open EFLPairs (Proper)
open EFL13Geometry (Linear Covers)

theorem six_triples (F : Family) (A : Anchors) (inj : Function.Injective A)
    (anchored : ∀ j, A j ∈ F ∧ (A j).card = 3)
    (size : ∀ L ∈ F, 2 ≤ L.card) (linear : Linear F)
    (cover : ∀ L ∈ F, 3 ≤ L.card → ∃ j, A j = L) : ∃ c, Proper F c :=
  six_triples_of_coverage covered F A inj anchored size linear cover

/-- All complete thirteen-point spaces with 66 lines of length at most three. -/
theorem rank_three_66 (F : Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (num : F.card = 66)
    (cap : ∀ L ∈ F, L.card ≤ 3) : ∃ c, Proper F c :=
  rank_three_66_of_coverage covered F size linear cover num cap

#check @rank_three_66
end EFL66
