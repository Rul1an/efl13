module
public import EFL13.Outer8.AllBoxes
public import EFL13.BoxResults.S41
@[expose] public section
namespace EFLOuter8
open Finset EFLMask EFLRestColours EFLOuter8Keys
def highSpaces := allSpaces.filter (fun n => !(lowSpaces.contains n))
theorem count_high : highSpaces.length = 30 ∧ (highSpaces.map Prod.fst).Nodup := by decide +kernel

theorem sufficient (low : ∀ n ∈ EFLBoxResults.S41.remaining, KeyOK n)
    (high : ∀ n ∈ highSpaces, CanonicalOK n) : ∀ n ∈ allSpaces, CanonicalOK n := by
  intro n hn
  by_cases lo : n ∈ lowSpaces
  · intro k _ geom pending
    have old := EFLOuter8Keys.reduce (four_more (EFLBoxResults.S41.complete low)) n lo k
    exact old (all_owner hn k geom) geom pending
  · exact high n (List.mem_filter.mpr ⟨hn,by simpa using lo⟩)

theorem all_fixed_box {n : Nat × List Nat} (hn : n ∈ allSpaces) {q : Nat}
    (mq : q ∈ n.2) (sz : (decode 8 q).card = 4) (good : EFLFreeBox.CoverNode 0 n.2 n.2 0 []) :
    CanonicalOK n := by
  intro k valid g pending
  have own := all_owner hn k g
  have lim := all_limits hn k _ (base_mem _ _) own pending
  have fix := unmarked_large lim mq sz
  exact good k ⟨fun m hm _ => fix m hm,fun m hm j hj => disjoint_digits (all_bound n hn) g own hm hj⟩
    (by simp [Fits]) valid g
end EFLOuter8
namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLNextDec10
theorem thirteen_with_low_eleven_and_high_thirty
    (low : ∀ n ∈ EFLBoxResults.S41.remaining, EFLOuter8Keys.KeyOK n)
    (high : ∀ n ∈ EFLOuter8.highSpaces, EFLOuter8.CanonicalOK n)
    (lower : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤4) → PendingQuad33 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 :=
  thirteen_with_all_rank_five_keys (EFLOuter8.sufficient low high) lower
end Erdos19
