module
public import EFL13.M33Three.QuadNinePivot3
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13Geometry (Family count)
open Cells
variable {Y : Line} {T : Family} {σ : Point ↪ Point}
theorem inNet_send (σ : Point ↪ Point) (h : M ∈ net Y T) :
    M.map σ ∈ net (Y.map σ) (send σ T) := by
  rcases mem_union.mp h with k|k
  · exact mem_union_left _ (mem_image_of_mem _ k)
  obtain ⟨i,j⟩ := mem_filter.mp k
  obtain ⟨a,b⟩ := mem_powersetCard.mp i
  refine mem_union_right _ (mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨map_subset_map.mpr a,by rw [card_map,b]⟩,?_⟩)
  intro N n s
  obtain ⟨D,d,rfl⟩ := mem_image.mp n
  exact j _ d (map_subset_map.mp s)

theorem pullWorks {c : Line → Shade} (w : Works (Y.map σ) (send σ T) c) :
    Works Y T (fun e => c (e.map σ)) := by
  intro M m N n ne hit
  obtain ⟨x,h,k⟩ := not_disjoint_iff.mp hit
  exact w _ (inNet_send σ m) _ (inNet_send σ n)
    (fun e => ne (map_injective σ e))
    (not_disjoint_iff.mpr ⟨_,mem_map_of_mem σ h,mem_map_of_mem σ k⟩)

theorem pullFits {c : Line → Shade} (w : Fits c u (send σ T)) :
    Fits (fun e => c (e.map σ)) u T := by
  constructor
  · intro M m N n eq
    exact map_injective σ (w.1 (mem_image_of_mem _ m) (mem_image_of_mem _ n) eq)
  · exact fun _ m => w.2 _ (mem_image_of_mem _ m)

theorem Quad.onRows (S : Quad F L) (P : Order4 F L) (i : Fin 4) :
    P.R i ⊆ net (outside L) (outer F L) := by
  intro e h
  obtain ⟨M,m,rfl⟩ := mem_image.mp h
  obtain ⟨fm,ne,_,two⟩ := mem_filter.mp (mem_thru.mp m).1
  exact S.onNet (mem_filter.mpr ⟨fm,Or.inr two⟩) ne

theorem Quad.usedRows (S : Quad F L) (P : Order4 F L) (x : Point) :
    (univ.filter (fun i => x ∈ support (P.R i))).card ≤ deg (Anc F L) x := by
  apply LL.countVia _ (thru (Anc F L) x) (fun i M => (P.anchor i).val ∈ M)
  · intro i h
    obtain ⟨e,m,k⟩ := mem_biUnion.mp (mem_filter.mp h).2
    obtain ⟨M,j,rfl⟩ := mem_image.mp m
    obtain ⟨q,a⟩ := mem_thru.mp j
    exact ⟨M,mem_thru.mpr ⟨q,(mem_sdiff.mp k).1⟩,a⟩
  · intro i _ j _ M m a b
    apply P.anchor.injective
    apply Subtype.ext
    by_contra ne
    obtain ⟨fm,ml,_⟩ := mem_filter.mp (mem_thru.mp m).1
    exact ml (S.g.eq fm S.hl ne a b (P.anchor i).property (P.anchor j).property)

theorem Quad.fourRows (S : Quad F L) (total : count F 3 = 19) (n : (outer F L).card = 3)
    (a : Point) (ha : a ∈ L) : r F L a = 4 := by
  have rows : (∑ x ∈ L, r F L x) = (Anc F L).card := by
    simpa only [one_mul,deg,r] using Vacancy.doubleCount (Anc F L) L 1
      (fun _ hm => (S.anc hm).2.1)
  have bd : (∑ y ∈ L.erase a, r F L y) ≤ ∑ _y ∈ L.erase a, 4 :=
    sum_le_sum fun y m => (S.row y (mem_erase.mp m).2).1
  rw [sum_const,card_erase_of_mem ha,S.four,smul_eq_mul] at bd
  rw [← add_sum_erase L _ ha] at rows
  rw [S.tally] at total
  have := (S.row a ha).1
  omega
end EFL13M33Three.QuadNine
