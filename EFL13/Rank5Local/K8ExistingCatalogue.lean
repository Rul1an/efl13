module
public import EFL13.SubmissionK8All
@[expose] public section
namespace EFLK8OneCatalogue
open Erdos19 Finset EFL13Geometry EFL13Completion EFLK8Rows EFLK8Transport EFLK8Second EFLMask EFLK8Third EFLK8Fourth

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

private theorem fourth_of_components (ms : List Nat) (ok : Admissible ms)
    (enough : 8 ≤ ∑ i : Fin 4, (bits ms i).card)
    (h : Complete (ms[0]?.getD 0) (ms[1]?.getD 0) (ms[2]?.getD 0)) :
    Colorable (EFLK8Packing.family ms) := by
  have hh := ok.length
  obtain _ | ⟨a,l⟩ := ms
  · simp at hh
  obtain _ | ⟨b,l⟩ := l
  · simp at hh
  obtain _ | ⟨c,l⟩ := l
  · simp at hh
  obtain _ | ⟨d,l⟩ := l
  · simp at hh
  obtain _ | ⟨e,l⟩ := l
  · exact h d ok enough
  · simp at hh

private theorem fourth : ∀ r s, (r,s) ∈ starts → ∀ t ∈ kids r s, Complete r s t := by
  intro r s hs t
  simp only [starts,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hs
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact P1_2.coversThird t
  · exact P1_132.coversThird t
  · exact P1_8192.coversThird t
  · exact P1_8200.coversThird t
  · exact P1_8720.coversThird t
  · exact P1_294912.coversThird t
  · exact P1_294944.coversThird t
  · exact P1_5373952.coversThird t
  · exact P132_258.coversThird t
  · exact P132_264.coversThird t
  · exact P132_528.coversThird t
  · exact P132_8720.coversThird t
  · exact P132_17408.coversThird t
  · exact P132_17440.coversThird t
  · exact P132_4194305.coversThird t
  · exact P132_4194336.coversThird t
  · exact P132_4194562.coversThird t
  · exact P132_4194592.coversThird t
  · exact P132_4196416.coversThird t
  · exact P132_4263936.coversThird t
  · exact P132_50331648.coversThird t
  · exact P132_50331649.coversThird t
  · exact P8720_16672.coversThird t
  · exact P8720_17412.coversThird t
  · exact P8720_17440.coversThird t
  · exact P8720_18496.coversThird t
  · exact P8720_331776.coversThird t
  · exact P8720_1179649.coversThird t
  · exact P8720_134217860.coversThird t
  · exact P8720_134218760.coversThird t

private theorem short_catalogue : ∀ ms, Admissible ms → ms[0]?.getD 0 ∈ FirstOrbit.initialCodes →
       ms[1]?.getD 0 ∈ shortSeconds (ms[0]?.getD 0) →
       8 ≤ (∑ i : Fin 4, (bits ms i).card) → (∑ i : Fin 4, (bits ms i).card) ≤ 14 →
       40 ≤ (EFLK8Packing.family ms).card → (EFLK8Packing.family ms).card ≤ 54 →
       ¬ closedOrbit ms → Colorable (EFLK8Packing.family ms) := by
  intro ms ok root second total _ _ _ _
  obtain ⟨v,good,first,sec,third⟩ := normalize ok root second total
  let next := move v ms
  have legal : Admissible next := admissible_move v good ok
  have h0 := (at_move ok v 0 (by decide)).trans first
  have h1 := (at_move ok v 1 (by decide)).trans sec
  have h2 := at_move ok v 2 (by decide)
  have pairmem := List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp firsts _ root) _ second)
  have short : (next[0]?.getD 0,next[1]?.getD 0) ∈ starts := by simpa only [next,h0,h1] using pairmem
  have row : next[2]?.getD 0 ∈ kids (next[0]?.getD 0) (next[1]?.getD 0) := by
    simpa only [next,h0,h1,h2] using third
  have enough : 8 ≤ ∑ i : Fin 4, (bits next i).card := by
    have e : Function.Injective (edgeAt v) := (packed v good).edge.injective
    simpa only [next,bits_move v ok,card_image_of_injective _ e] using total
  apply colour_of_move v good ok
  exact fourth_of_components next legal enough (fourth _ _ short _ row)

theorem one_unused (Q : Family) (g : LL.Space Q) (h : oneUnusedPairProjection Q) : Colorable Q := by
  obtain ⟨le,L,hl,five,pairs,u,hu,empty,others⟩ := h
  obtain ⟨f,q⟩ := EFLK8LineCount.shape g hl five pairs
  by_cases large : 40 ≤ Q.card
  · obtain ⟨p,raw,h,root,total,eq⟩ := FirstOrbit.firstCode g hl five pairs u hu empty others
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
    · apply short_catalogue ms ok rt short _ high (size.symm ▸ large) (size.symm ▸ le) closed
      have ei : Function.Injective (edgeAt s) := (packed s inj).edge.injective
      simpa only [ms,bits_move s h,card_image_of_injective _ ei] using total le
    · exact perfect_colour ok ((take_two ok).symm ▸ perf)
    · have h2 : (bits ms 1).card ≤ (bits ms 2).card := ok.sorted (show (1 : Fin 4) ≤ 2 by decide)
      have h3 : (bits ms 1).card ≤ (bits ms 3).card := ok.sorted (show (1 : Fin 4) ≤ 3 by decide)
      change 15 ≤ (bits ms 0).card + 3*(bits ms 1).card at impossible
      rw [Fin.sum_univ_four] at high
      omega
  · have cap (M) (hm : M ∈ Q) : M.card ≤ 5 := by
      by_cases eq : M = L
      · simp [eq,five]
      · have meet := g.linear M hm L hl eq
        have part := card_sdiff_add_card_inter M L
        by_contra! h
        have outside : 2 ≤ (M \ L).card := by omega
        have hp : M ∈ LL.Hp Q L := mem_filter.mpr ⟨hm,.inr outside⟩
        have hc := (LL.hp_cases hp).resolve_left eq
        have exactTwo := pairs M (mem_union.mpr hc)
        omega
    exact EFLK8Star.few_lines g cap ⟨f,by omega⟩ hl five pairs u hu empty (by omega)

end EFLK8OneCatalogue
