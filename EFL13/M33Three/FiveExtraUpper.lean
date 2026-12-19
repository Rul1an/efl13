module
public import EFL13.M33Three.FiveExtraLift
public import EFL13.M33Three.FiveVacancyMid

@[expose] public section

namespace EFL13M33Three.Vacancy
open Finset LL EFLOuter8 EFL13Completion
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line}

theorem upperTables {n : Nat × List Nat} (m : n ∈ allSpaces)
    (h : Need (sys n.2)) (five : 5 ≤ (trip (sys n.2)).card) : CoversRows (sys n.2) := by
  obtain ⟨lo,hi⟩ := scope m h
  have bound : ∀ r ∈ allSpaces, 55 ≤ r.1 → r.1 ≤ 65 →
      (trip (sys r.2)).card ≤ 4 := by decide +kernel
  have lt : n.1 < 55 := by
    by_contra! h
    exact (by omega : ¬ 5 ≤ 4) (five.trans (bound n m h hi))
  by_cases b48 : 48 ≤ n.1
  ·
    have key : ∀ r ∈ allSpaces, 48 ≤ r.1 → r.1 < 55 →
        r.2 = [7, 25, 42, 52, 76, 33, 65, 129, 18, 66, 130, 132, 136, 80, 144, 96, 160, 192] ∨
        r.2 = [7, 25, 42, 52, 193, 33, 18, 66, 130, 12, 68, 132, 72, 136, 80, 144, 96, 160] ∨
        r.2 = [7, 25, 42, 76, 112, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136, 144, 160, 192] ∨
        r.2 = [7, 25, 42, 76, 146, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80, 96, 160, 192] ∨
        r.2 = [7, 25, 42, 76, 176, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136, 80, 96, 192] ∨
        r.2 = [7, 25, 42, 84, 164, 33, 65, 129, 18, 66, 130, 12, 72, 136, 48, 144, 96, 192] ∨
        r.2 = [7, 25, 42, 84, 224, 33, 65, 129, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144] := by decide +kernel
    rcases key n m (by omega) (by omega) with e|e|e|e|e|e|e
    · rw [e];exact rows48
    · rw [e];exact rows49
    · rw [e];exact rows50
    · rw [e];exact rows51
    · rw [e];exact rows52
    · rw [e];exact rows53
    · rw [e];exact rows54
  by_cases b42 : 42 ≤ n.1
  ·
    have key : ∀ r ∈ allSpaces, 42 ≤ r.1 → r.1 < 48 →
        r.2 = [7, 25, 42, 52, 76, 82, 33, 65, 129, 130, 132, 136, 144, 96, 160, 192] ∨
        r.2 = [7, 25, 42, 52, 76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192] ∨
        r.2 = [7, 25, 42, 52, 76, 193, 33, 18, 66, 130, 132, 136, 80, 144, 96, 160] ∨
        r.2 = [7, 25, 42, 76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192] ∨
        r.2 = [7, 25, 42, 76, 146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80] ∨
        r.2 = [7, 25, 42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96] := by decide +kernel
    rcases key n m (by omega) (by omega) with e|e|e|e|e|e
    · rw [e];exact rows42
    · rw [e];exact rows43
    · rw [e];exact rows44
    · rw [e];exact rows45
    · rw [e];exact rows46
    · rw [e];exact rows47
  have key : ∀ r ∈ allSpaces, 38 ≤ r.1 → r.1 < 42 →
      r.2 = [7,25,42,52,76,82,97,129,130,132,136,144,160,192] ∨
      r.2 = [7,25,42,52,76,82,161,65,130,132,136,144,96,192] ∨
      r.2 = [7,25,42,52,76,146,193,33,66,132,136,80,96,160] ∨
      r.2 = [7,25,42,76,112,146,164,33,65,129,66,20,136,192] := by decide +kernel
  rcases key n m lo (by omega) with e|e|e|e
  · rw [e];exact rows38
  · rw [e];exact rows39
  · rw [e];exact rows40
  · rw [e];exact rows41

theorem Sparse.top (S : Sparse F L) (five : 5 ≤ (outer F L).card) (few : (outer F L).card ≤ 7)
    (bad : ∃ M ∈ outer F L, ∃ N ∈ outer F L, M ≠ N ∧ ¬ Disjoint M N) :
    ∃ U C, Seven F L U C := by
  classical
  · obtain ⟨M,m,N,n,ne,hit⟩ := bad
    obtain ⟨j,out,q,r,mem,canon⟩ := all_geometric S.g S.five
      (fun X h u => (S.cap X h u).trans (by decide))
    let k := q.symm.toEmbedding.trans j
    have eq : projected k F = sys r.2 := (reindex q j F).trans canon
    have H : SparseFrame F L k := ⟨S,fun x => out (q.symm x)⟩
    apply H.palette
    rw [eq]
    apply upperTables mem
    all_goals rw [← eq]
    case five => rwa [H.tripCount]
    refine ⟨H.limit, H.tripCount.le.trans few, ?_⟩
    rw [H.triples]
    obtain ⟨x,mx,nx⟩ := not_disjoint_iff.mp hit
    exact ⟨_,mem_image_of_mem _ m,_,mem_image_of_mem _ n,
      fun e => ne (H.inj (mem_union_right _ (mem_filter.mp m).1)
        (mem_union_right _ (mem_filter.mp n).1) e),
      H.meet (disjoint_left.mp (mem_filter.mp (mem_filter.mp m).1).2 mx) mx nx⟩



theorem Sparse.crossing (S : Sparse F L) (three : 3 ≤ (outer F L).card) :
    ∃ M ∈ outer F L, ∃ N ∈ outer F L, M ≠ N ∧ ¬ Disjoint M N := by
  by_contra! bad
  let D := outer F L
  have sub : D.biUnion id ⊆ ext L := by
    intro x h
    obtain ⟨M,m,hx⟩ := mem_biUnion.mp h
    exact mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (mem_filter.mp (mem_filter.mp m).1).2 hx⟩
  have sz (M) (h : M ∈ D) : (id M).card = 3 := (mem_filter.mp h).2
  have apart : (D : Set Line).PairwiseDisjoint id :=
    fun M m N n ne => bad M m N n ne
  have le := card_le_card sub
  rw [card_biUnion apart,sum_congr rfl sz,sum_const,smul_eq_mul,S.eight] at le
  change 3 ≤ D.card at three
  omega

theorem Sparse.fivePlus (S : Sparse F L)
    (five : 5 ≤ (outer F L).card) (seven : (outer F L).card ≤ 7)
    (ok : Fits (outer F L).card (emptyA F L).card (singleA F L).card) : Colorable F := by
  obtain ⟨_,_,p⟩ := S.top five seven (S.crossing (by omega))
  exact S.lift p (by omega) ok

theorem sixSeven (g : Space F) (hl : L ∈ F) (five : L.card=5)
    (cap : ∀ M ∈ F, M ≠ L → M.card ≤ 3) (many : 8 ≤ EFL13Geometry.count F 3)
    (lo : 6 ≤ (outer F L).card) (hi : (outer F L).card ≤ 7) : Colorable F := by
  have S : Sparse F L := ⟨g,hl,five,cap⟩
  apply S.fivePlus (by omega) hi
  apply manyOutside _ _ _ S.rowCount lo
  intro six
  have tot : 8 ≤ (Anc F L).card + (outer F L).card := by
    have d : Disjoint (Anc F L) (outer F L) :=
      anc_disjoint_out.mono_right (filter_subset _ _)
    rw [← card_union_of_disjoint d]
    apply many.trans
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

end EFL13M33Three.Vacancy
