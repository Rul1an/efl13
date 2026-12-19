module
public import EFL13.SubmissionK8Perfect
public import EFL13.Rank5Local.K8Shape
@[expose] public section

namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLK8Rows EFLK8Transport EFLK8Second EFLMask

def shortSeconds (r : Nat) := (children r).filter (fun w => (decode 28 w).card < 4)

theorem thirty : (FirstOrbit.initialCodes.map (fun r => (shortSeconds r).length)).sum = 30 := by decide +kernel

/-- A canonical second matching of size four has a previously certified prefix or uses
at least fifteen exterior pairs across the four sorted matchings. -/
private theorem entries : FirstOrbit.initialCodes.all (fun r => (children r).all (fun w =>
    (shortSeconds r).contains w || perfectPairs.contains [r,w] ||
    decide (15 ≤ (decode 28 r).card + 3*(decode 28 w).card))) = true := by decide +kernel

private theorem perfect_colour (ok : Admissible ms) (h : ms.take 2 ∈ perfectPairs) :
    Colorable (EFLK8Packing.family ms) := by
  have one (pre : List Nat) (done : EFLK8Node.Done pre) (eq : ms.take 2 = pre) :
      Colorable (EFLK8Packing.family ms) := by
    have hh : pre ++ ms.drop 2 = ms := by rw [← eq,List.take_append_drop]
    exact hh ▸ done (ms.drop 2) (hh.symm ▸ ok)
  simp only [perfectPairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with e | e | e | e
  · exact one _ EFLK8Case41.N132_50331906.complete e
  · exact one _ EFLK8Case41.N1_297024.complete e
  · exact one _ EFLK8Case41.N132_297024.complete e
  · exact one _ EFLK8Case41.N132_4204608.complete e

private theorem take_two (ok : Admissible ms) : ms.take 2 = [ms[0]?.getD 0,ms[1]?.getD 0] := by
  obtain _ | ⟨a,rest⟩ := ms
  · have hh := ok.length; simp at hh
  obtain _ | ⟨b,rest⟩ := rest
  · have hh := ok.length; simp at hh
  rfl

theorem thirteen_of_thirty_k8_pairs_and_remaining
    (catalogue : ∀ ms, Admissible ms → ms[0]?.getD 0 ∈ FirstOrbit.initialCodes →
       ms[1]?.getD 0 ∈ shortSeconds (ms[0]?.getD 0) →
       8 ≤ (∑ i : Fin 4, (bits ms i).card) → (∑ i : Fin 4, (bits ms i).card) ≤ 14 →
       40 ≤ (EFLK8Packing.family ms).card → (EFLK8Packing.family ms).card ≤ 54 →
       ¬ closedOrbit ms → Colorable (EFLK8Packing.family ms))
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → EFLNextDec10.Pending80 Q →
      ¬ additionalShortCase Q → ¬ closedExtra Q → ¬ smallPairProjection Q →
      ¬ oneUnusedPairProjection Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_outside_small_pair_projections
  intro Q sz lin cov cap pending extra nc few
  by_cases found : oneUnusedPairProjection Q
  · obtain ⟨le,L,hl,five,pairs,u,hu,empty,others⟩ := found
    have g : LL.Space Q := ⟨sz,lin,cov⟩
    obtain ⟨f,q⟩ := EFLK8LineCount.shape g hl five pairs
    have large : 40 ≤ Q.card := by
      by_contra! less
      exact few ⟨f,by change EFL13Rank5.countL Q 4 ≤ 1; omega,by omega,L,hl,five,pairs,u,hu,empty⟩
    obtain ⟨p,raw,h,root,total,eq⟩ := FirstOrbit.firstCode g hl five pairs u hu empty others
    obtain ⟨s,inj,fix,second⟩ := normalizeSecond h root
    let ms := move s raw
    have ok : Admissible ms := admissible_move s inj h
    have first : ms[0]?.getD 0 = raw[0]?.getD 0 := (at_move h s 0 (by decide)).trans fix
    have rt : ms[0]?.getD 0 ∈ FirstOrbit.initialCodes := first.symm ▸ root
    have ch : ms[1]?.getD 0 ∈ children (ms[0]?.getD 0) := by
      rw [first,at_move h s 1 (by decide)]
      exact second
    have size : (EFLK8Packing.family ms).card = Q.card := by
      rw [← size_move s inj h,eq,EFL13RankSixCatalogue.permFamily,card_image_of_injective _ (map_injective _)]
    have whole := EFLK8LineCount.upper ok
    have high : (∑ i : Fin 4, (bits ms i).card) ≤ 14 := by omega
    apply EFL13RankSixCatalogue.colorable_of_permFamily p
    rw [← eq]
    apply colour_of_move s inj h
    change Colorable (EFLK8Packing.family ms)
    by_cases closed : closedOrbit ms
    · exact closedOrbit_colour ok closed
    have data := List.all_eq_true.mp (List.all_eq_true.mp entries _ rt) _ ch
    simp only [Bool.or_eq_true,List.contains_iff_mem,decide_eq_true_eq] at data
    rcases data with (short | perf) | impossible
    · apply catalogue ms ok rt short _ high (size.symm ▸ large) (size.symm ▸ le) closed
      have ei : Function.Injective (edgeAt s) := (packed s inj).edge.injective
      simpa only [ms,bits_move s h,card_image_of_injective _ ei] using total le
    · exact perfect_colour ok ((take_two ok).symm ▸ perf)
    · have h2 : (bits ms 1).card ≤ (bits ms 2).card := ok.sorted (show (1 : Fin 4) ≤ 2 by decide)
      have h3 : (bits ms 1).card ≤ (bits ms 3).card := ok.sorted (show (1 : Fin 4) ≤ 3 by decide)
      change 15 ≤ (bits ms 0).card + 3*(bits ms 1).card at impossible
      rw [Fin.sum_univ_four] at high
      omega
  · exact remaining Q sz lin cov cap pending extra nc few found

end Erdos19
