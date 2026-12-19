module
public import EFL13.M33Three.OutsideIncidence
public import Mathlib.Combinatorics.Hall.Basic
@[expose] public section
namespace EFL13M33Three.TripleHall
open EFL13Geometry Outside Finset

/-- A partial triple system supported on at most eight points has at most as many triples as points. -/
theorem small_support {Q S : Family} (lin : Linear Q) (sub : S ⊆ tri Q)
    (small : (S.biUnion id).card ≤ 8) : S.card ≤ (S.biUnion id).card := by
  let U := S.biUnion id
  have within {L : Line} (hl : L ∈ S) : L ⊆ U :=
    fun _ hx => mem_biUnion.mpr ⟨L,hl,hx⟩
  have ht : tri S = S := filter_true_of_mem (fun L hl => (mem_filter.mp (sub hl)).2)
  have cap (p) (hp : p ∈ U) : degree S p ≤ 3 := by
    let D := S.filter (p ∈ ·)
    have size (L) (h : L ∈ D) : (L.erase p).card = 2 := by
      obtain ⟨hs,hp⟩ := mem_filter.mp h
      rw [card_erase_of_mem hp,(mem_filter.mp (sub hs)).2]
    have dis (L) (hl : L ∈ D) (M) (hm : M ∈ D) (ne : L ≠ M) :
        Disjoint (L.erase p) (M.erase p) :=
      EFL13M33Three.punctured_disjoint lin p (mem_filter.mp (sub (mem_filter.mp hl).1)).1
        (mem_filter.mp (sub (mem_filter.mp hm).1)).1 (mem_filter.mp hl).2 (mem_filter.mp hm).2 ne
    have incl : D.biUnion (fun L => L.erase p) ⊆ U.erase p := by
      intro x hx
      obtain ⟨L,hl,xl⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp xl).1,within (mem_filter.mp hl).1 (mem_erase.mp xl).2⟩
    have bound := card_le_card incl
    rw [card_biUnion dis,sum_congr rfl size,sum_const,smul_eq_mul,card_erase_of_mem hp] at bound
    rw [degree,ht]
    change D.card ≤ 3
    change U.card ≤ 8 at small
    omega
  have bound := sum_le_sum cap
  rw [incidence,ht,sum_congr rfl (fun L hl => show (U ∩ L).card = 3 by
    rw [inter_eq_right.mpr (within hl),(mem_filter.mp (sub hl)).2]),
    sum_const,smul_eq_mul,sum_const,smul_eq_mul] at bound
  change S.card ≤ U.card
  omega

/-- Ten triples with support at least ten always have distinct representatives. -/
theorem representatives {Q : Family} (lin : Linear Q) (ten : (tri Q).card = 10)
    (support : 10 ≤ ((tri Q).biUnion id).card) :
    ∃ f : ↥(tri Q) → Fin 13, Function.Injective f ∧ ∀ T, f T ∈ T.val := by
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective (fun t : ↥(tri Q) => t.val)).mp
  intro s
  let S := s.map (Function.Embedding.subtype (· ∈ tri Q))
  have sub : S ⊆ tri Q := by
    intro T ht
    obtain ⟨L,_,rfl⟩ := mem_map.mp ht
    exact L.property
  have eq : S.biUnion id = s.biUnion (fun t => t.val) := by
    ext x
    simp [S]
  rw [← eq,← show S.card = s.card from card_map _]
  by_cases small : (S.biUnion id).card ≤ 8
  · exact small_support lin sub small
  have le := (card_le_card sub).trans ten.le
  by_cases full : S.card = 10
  · have all := eq_of_subset_of_card_le sub (by omega)
    rw [all,ten]
    exact support
  · omega

end EFL13M33Three.TripleHall
