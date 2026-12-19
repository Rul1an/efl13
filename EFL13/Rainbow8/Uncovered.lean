module
public import EFL13.Rainbow8.Capacity
@[expose] public section
namespace EFLRainbow8
open Finset
def uncovered (k : Nat → Fin 6) : Finset (Fin 8) :=
  univ.filter fun x => ∀ m ∈ edges, x ∈ vertices m → k m = 0

private theorem four_outside : ∀ U : Finset (Fin 8), 4 ≤ U.card →
    (edges.toFinset.filter (fun m => Disjoint (vertices m) U)).card ≤ 6 := by decide +kernel
theorem fewer_than_four (k : Nat → Fin 6) (heavy : ∀ i, 2 ≤ (assigned k i).card) :
    (uncovered k).card ≤ 3 := by
  let used := edges.toFinset.filter fun m => k m ≠ 0
  have dis : (↑(univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint (assigned k) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro m hi hj
    have inj : Function.Injective digit := by decide +kernel
    exact ne (inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  have sub : (univ.biUnion (assigned k)) ⊆ used := by
    intro m hm
    obtain ⟨i,_,mi⟩ := mem_biUnion.mp hm
    have ⟨edge,eq⟩ := mem_filter.mp mi
    apply mem_filter.mpr ⟨edge,?_⟩
    rw [eq]
    exact (by decide +kernel : ∀ j, digit j ≠ 0) i
  have ten : 10 ≤ used.card := calc
    10 = ∑ _i : Fin 5, 2 := by decide +kernel
    _ ≤ ∑ i : Fin 5, (assigned k i).card := sum_le_sum fun i _ => heavy i
    _ = _ := (card_biUnion dis).symm
    _ ≤ _ := card_le_card sub
  by_contra! h
  have crossed : used ⊆ edges.toFinset.filter (fun m => Disjoint (vertices m) (uncovered k)) := by
    intro m hm
    obtain ⟨em,marked⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨em,disjoint_left.mpr (fun x xm xu =>
      marked ((mem_filter.mp xu).2 m (List.mem_toFinset.mp em) xm))⟩
  have := (card_le_card crossed).trans (four_outside _ h)
  omega

private theorem seven : ∀ x : Fin 8, (edges.toFinset.filter (fun m => x ∈ vertices m)).card = 7 := by decide +kernel
theorem miss_exists (f : Nat → Shade) (x : Fin 8) : ∃ s, x ∈ missingAt f s := by
  let inc := edges.toFinset.filter fun m => x ∈ vertices m
  have bound : (inc.image f).card ≤ 7 := (card_image_le).trans (seven x).le
  have eight : (univ : Finset Shade).card = 8 := by decide +kernel
  have missing : ∃ s : Shade, s ∉ inc.image f := by
    by_contra! h
    have le := card_le_card (show (univ : Finset Shade) ⊆ inc.image f from fun v _ => h v)
    omega
  obtain ⟨s,out⟩ := missing
  refine ⟨s,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
  intro h
  obtain ⟨m,hm,xm⟩ := mem_biUnion.mp h
  obtain ⟨em,eq⟩ := mem_filter.mp hm
  exact out (mem_image.mpr ⟨m,mem_filter.mpr ⟨em,xm⟩,eq⟩)
end EFLRainbow8
