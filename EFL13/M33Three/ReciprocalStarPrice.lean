module
public import EFL13.M33Three.ReciprocalNineteen
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Finset
variable {Q : Family}
set_option maxHeartbeats 4800000
theorem starPrice (lin : Linear Q) (p : Fin 13) (six : degree Q p = 6) :
    (∑ T ∈ (tri Q).filter (p ∈ ·), weight60 Q T) =
      (∑ x : Fin 13, 60 / degree Q x) + 50 := by
  let S := (tri Q).filter (p ∈ ·)
  have size (L) (h : L ∈ S) : (L.erase p).card = 2 := by
    obtain ⟨lt,pl⟩ := mem_filter.mp h
    rw [card_erase_of_mem pl, (mem_filter.mp lt).2]
  have dis (L) (h : L ∈ S) (M) (j : M ∈ S) (ne : L ≠ M) : Disjoint (L.erase p) (M.erase p) :=
    EFL13M33Three.punctured_disjoint lin p (mem_filter.mp (mem_filter.mp h).1).1
      (mem_filter.mp (mem_filter.mp j).1).1 (mem_filter.mp h).2 (mem_filter.mp j).2 ne
  have sub : S.biUnion (fun L => L.erase p) ⊆ (univ : Line).erase p := by
    intro x h
    obtain ⟨L,_,xl⟩ := mem_biUnion.mp h
    exact mem_erase.mpr ⟨(mem_erase.mp xl).1,mem_univ _⟩
  change S.card = 6 at six
  have eq : S.biUnion (fun L => L.erase p) = (univ : Line).erase p := by
    apply eq_of_subset_of_card_le sub
    rw [card_biUnion dis, sum_congr rfl size, sum_const, smul_eq_mul,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin,six]
  let f := fun x => 60 / degree Q x
  have fp : f p = 10 := by change 60 / S.card = 10;rw [six]
  have step (T) (m : T ∈ S) : weight60 Q T = (∑ x ∈ T.erase p, f x) + f p :=
    (sum_erase_add _ f (mem_filter.mp m).2).symm
  have all := sum_erase_add univ f (mem_univ p)
  rw [← eq,sum_biUnion dis,fp] at all
  change (∑ T ∈ S, weight60 Q T) = (∑ x, f x) + 50
  rw [sum_congr rfl step,sum_add_distrib,sum_const,smul_eq_mul,six,fp]
  omega
end EFL13M33Three.Outside
