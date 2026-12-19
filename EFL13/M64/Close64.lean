module
public import EFL13.M64.AssemblyCore
public import EFL13.M64Reduction
public import EFL13.AllFour
@[expose] public section

namespace EFL64Geometry
open Finset
open EFL13Geometry (Linear Covers)
open EFLPairs.Exact13 (excess excess_count)

private theorem rank_three_from_transport (witness : EFL64Parents.TransportedSevenCoverage)
    (F : EFL66.Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 64)
    (rank : ∀ L ∈ F, L.card ≤ 3) : ∃ c, EFLPairs.Proper F c := by
  let T := F.filter fun L => L.card = 3
  have total := excess_count F size linear cover
  have eq : (∑ L ∈ F, excess L) = T.card * 2 := by
    calc
      _ = ∑ L ∈ F, (if L.card = 3 then 2 else 0) := by
        apply sum_congr rfl
        intro L hl
        have lo := size L hl
        have hi := rank L hl
        rcases (show L.card = 2 ∨ L.card = 3 by omega) with two | three
        · simp [excess,two]
        · simp [excess,three]
      _ = _ := by rw [← sum_filter]; simp [T]
  have hcard : Fintype.card T = 7 := by
    rw [Fintype.card_coe]
    omega
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let A (j : Fin 7) : Line := (e j).val
  apply EFL64Parents.seven_of_transported witness F A (Subtype.val_injective.comp e.injective)
    (fun j => mem_filter.mp (e j).property) size linear
  intro L hl long
  have hi := rank L hl
  have inside : L ∈ T := mem_filter.mpr ⟨hl,by omega⟩
  obtain ⟨j,eq⟩ := e.surjective ⟨L,inside⟩
  exact ⟨j,congrArg Subtype.val eq⟩

theorem color_64_of_tables (geometry : ∀ i, ParentCoverage i) (tables : TargetTables)
    (F : EFL66.Family) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : Linear F) (cover : Covers F) (m : F.card = 64) :
    ∃ c, EFLPairs.Proper F c := by
  rcases EFL4Long.rank_three_or_at_most_four_64 F size linear cover m with rank | few
  · exact rank_three_from_transport (transported_of_tables geometry tables) F size linear cover m rank
  · exact EFL4Long.color_at_most_four F size linear few

end EFL64Geometry
