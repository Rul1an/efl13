module
public import EFL13.M33Three.QuadNineNextUse
public import EFL13.M33Three.QuadNineColdFinish
public import EFL13.M33Three.QuadNineDone4
public import EFL13.M33Three.QuadNineLimits19
@[expose] public section
namespace EFL13M33Three.QuadNine
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family Linear count)
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 4800000
variable {F : Family} {L : Line}
def CompleteThree := ∀ G ∈ types3, Stripe3.Two.Next.Supply (model G)

theorem Quad.dense (S : Quad F L) (tab : CompleteThree)
    (many : 15 + (outer F L).card ≤ count F 3)
    (few : (outer F L).card ≤ 4) (upper : count F 3 ≤ 19) : Colorable F := by
  by_cases lo : (outer F L).card ≤ 2
  · exact S.packedRows many lo
  by_cases four : (outer F L).card = 4
  · exact S.nineteenFour (by omega) four
  by_cases eq : count F 3 = 18
  · exact S.shortThree eq (by omega) tab
  exact S.nineteenThree (by omega) (by omega)

theorem Quad.medium (S : Quad F L) (tab : CompleteThree)
    (many : 17 ≤ count F 3) (upper : count F 3 ≤ 19) :
    Colorable F ∨ (count F 3 ≤ 14 + (outer F L).card ∧ (outer F L).card ≤ 7 ∧
      (count F 3 = 19 → (outer F L).card ≤ 6) ∧ Crossing F L ∧ (LowAnchor F L ∨ Hub F L)) := by
  by_cases col : Colorable F
  · exact Or.inl col
  obtain ⟨_,hi,cross,lane⟩ := (S.corridor17 many).resolve_left col
  have tight : count F 3 = 19 → (outer F L).card ≤ 6 := by
    intro e
    have := ((S.window19 e).resolve_left col).1
    simp only [mem_insert,mem_singleton] at this
    omega
  refine Or.inr ⟨?_,hi,tight,cross,lane⟩
  by_contra! h
  exact col (S.dense tab (by omega) (by omega) upper)

theorem Quad.remainingTwo19 (S : Quad F L) (total : count F 3 = 19)
    (five : (outer F L).card = 5 → Colorable F)
    (six : (outer F L).card = 6 → Colorable F) : Colorable F :=
  S.remaining19 total (S.nineteenFour total) five six

theorem packedCompletion {Q : Family}
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 15 + (outer Q L).card ≤ count Q 3) (few : (outer Q L).card ≤ 4)
    (upper : count Q 3 ≤ 19) (tab : CompleteThree) : Colorable Q := by
  have S := makeQuad sz lin hl four cap (by omega)
  have same : count (completion Q) 3 = count Q 3 := by
    unfold count
    apply congrArg Finset.card
    apply Subset.antisymm _ (filter_subset_filter _ (subset_completion Q))
    intro M h
    obtain ⟨m,c⟩ := mem_filter.mp h
    rcases mem_union.mp m with orig|new
    · exact mem_filter.mpr ⟨orig,c⟩
    · have := (mem_missing.mp new).1
      omega
  have sub : outer (completion Q) L ⊆ outer Q L := by
    intro M h
    obtain ⟨o,c⟩ := mem_filter.mp h
    obtain ⟨m,d⟩ := mem_filter.mp o
    rcases mem_union.mp m with orig|new
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨orig,d⟩,c⟩
    · have := (mem_missing.mp new).1
      omega

  have := card_le_card sub
  exact of_completion (S.dense tab (by omega) (by omega) (by omega))
end EFL13M33Three.QuadNine
