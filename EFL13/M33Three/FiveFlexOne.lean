module
public import EFL13.M33Three.FiveFlexBoth
public import EFL13.M33Three.FiveFlexF67
public import EFL13.M33Three.FiveFlexLinear

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex
open Finset LL EFLOuter8 EFL13Completion
variable {F : Finset Line} {L : Line}
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem exactBudget (S : Sparse F L) :
    EFL13Geometry.count F 3 + 4*(emptyA F L).card + 3*(singleA F L).card ≤ 20+(outer F L).card := by
  have tot : EFL13Geometry.count F 3 ≤ (Anc F L).card + (outer F L).card := by
    have d : Disjoint (Anc F L) (outer F L) :=
      anc_disjoint_out.mono_right (filter_subset _ _)
    rw [← card_union_of_disjoint d]
    apply card_le_card
    intro M hm
    obtain ⟨m,sz⟩ := mem_filter.mp hm
    by_cases dis : Disjoint M L
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨m,dis⟩,sz⟩)
    have ne : M ≠ L := by rintro rfl; have := S.five; omega
    have one := meet_le S.g S.hl m ne
    have c := card_sdiff_add_card_inter M L
    exact mem_union_left _ (mem_filter.mpr ⟨m,ne,dis,by omega⟩)
  
  have := S.budget
  omega


theorem oneLight (S : Sparse F L) (many : 11 ≤ EFL13Geometry.count F 3)
    (one : (outer F L).card = 1) (lo : 3 ≤ (light F L).card) : Colorable F := by
  obtain ⟨j,out,q,r,mem,canon⟩ := all_geometric S.g S.five
    (fun X h u => (S.cap X h u).trans (by decide))
  let k := q.symm.toEmbedding.trans j
  have eq : projected k F = sys r.2 := (reindex q j F).trans canon
  have H : SparseFrame F L k := ⟨S,fun x => out (q.symm x)⟩
  have key : ∀ t ∈ allSpaces, (∀ b ∈ sys t.2, b.card ≤ 3) → (trip (sys t.2)).card=1 →
      t.2 = F67.input := by decide +kernel
  have e := key r mem (by rw [← eq];exact H.limit) (by rw [← eq,H.tripCount,one])
  have data := F67.result
  rw [e] at eq
  rw [← eq] at data
  have w := exactBudget S
  have := splitLight F L
  exact data.repairOne H lo (by omega) (by omega)

theorem oneOutside (S : Sparse F L) (many : 11 ≤ EFL13Geometry.count F 3)
    (one : (outer F L).card = 1) : Colorable F := by
  by_cases lo : 3 ≤ (light F L).card
  · exact oneLight S many one lo
  apply apartFew S.g.linear S.g.size S.hl S.five S.cap _ (by omega)
  rw [outEq]
  intro M m N n ne
  exact (ne (card_le_one.mp one.le _ m _ n)).elim

theorem twelveApart (S : Sparse F L) (many : 12 ≤ EFL13Geometry.count F 3)
    (apart : (outer F L : Set Line).PairwiseDisjoint id) : Colorable F := by
  rcases apartTail S (by omega) apart with done|⟨low,_,high⟩
  · exact done
  exact oneOutside S (by omega) (by omega)

theorem twelve (base : Last11) (S : Sparse F L)
    (many : 12 ≤ EFL13Geometry.count F 3) : Colorable F := by
  rcases tailOnly base S (by omega) with done|⟨low,_,high⟩
  · exact done
  exact oneOutside S (by omega) (by omega)

end EFL13M33Three.Vacancy.Flex
