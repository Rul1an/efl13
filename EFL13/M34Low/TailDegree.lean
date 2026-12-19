module
public import EFL13.M34Low.Transport
public import EFL13.TriplePalette
public import EFL13.M26One.Result
public import EFL13.BKWKernel
@[expose] public section

namespace EFLM34Low
open Finset EFL13Geometry EFLThreeFivesM25 EFLM32Low

private theorem neighbors_pair {H : Family} {x y : Fin 13}
    (line : ({x,y} : Line) ∈ H) :
    (EFLCritical.neighbors H {x,y}).card + 2 ≤ deg H x + deg H y := by
  have inc : EFLCritical.neighbors H {x,y} ⊆
      (incident H x).erase {x,y} ∪ (incident H y).erase {x,y} := by
    intro L hL
    obtain ⟨er,z,hz⟩ := mem_filter.mp hL
    obtain ⟨zxy,zL⟩ := mem_inter.mp hz
    obtain ⟨ne,hH⟩ := mem_erase.mp er
    rcases mem_insert.mp zxy with rfl | hz
    · exact mem_union_left _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hH,zL⟩⟩)
    · obtain rfl := mem_singleton.mp hz
      exact mem_union_right _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hH,zL⟩⟩)
  have h := (card_le_card inc).trans (card_union_le _ _)
  have xh : {x,y} ∈ incident H x := mem_filter.mpr ⟨line,by simp⟩
  have yh : {x,y} ∈ incident H y := mem_filter.mpr ⟨line,by simp⟩
  rw [card_erase_of_mem xh,card_erase_of_mem yh] at h
  have xd : 0 < deg H x := card_pos.mpr ⟨_,xh⟩
  have yd : 0 < deg H y := card_pos.mpr ⟨_,yh⟩
  change _ ≤ deg H x - 1 + (deg H y - 1) at h
  omega

private def adjacent (L M : Line) : Prop := L ≠ M ∧ (L ∩ M).Nonempty

private instance (L M : Line) : Decidable (adjacent L M) :=
  inferInstanceAs (Decidable (L ≠ M ∧ (L ∩ M).Nonempty))

private theorem adjacent_symm {L M : Line} (h : adjacent L M) : adjacent M L :=
  ⟨h.1.symm,by simpa [inter_comm] using h.2⟩

private theorem kernels (S : Family) : ∃ K, BKW.IsKernel adjacent S K := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp [BKW.IsKernel]⟩
  | @insert a S ha ih =>
    obtain ⟨K,ks,kind,kabs⟩ := ih
    by_cases has : ∃ y ∈ K, adjacent a y
    · refine ⟨K,ks.trans (subset_insert _ _),kind,?_⟩
      intro L l absent
      rcases mem_insert.mp l with rfl | l
      · exact has
      · exact kabs L l absent
    · refine ⟨insert a K,insert_subset_insert a ks,?_,?_⟩
      · intro L l M m h
        rcases mem_insert.mp l with eL | lK <;> rcases mem_insert.mp m with eM | mK
        · exact h.1 (eL.trans eM.symm)
        · rw [eL] at h
          exact has ⟨M,mK,h⟩
        · rw [eM] at h
          exact has ⟨L,lK,adjacent_symm h⟩
        · exact kind L lK M mK h
      · intro L l absent
        have notA : L ≠ a := fun e => absent (e ▸ mem_insert_self _ _)
        have notK : L ∉ K := fun h => absent (mem_insert_of_mem h)
        obtain ⟨M,m,h⟩ := kabs L ((mem_insert.mp l).resolve_left notA) notK
        exact ⟨M,mem_insert_of_mem m,h⟩

theorem low_remaining_coloring (G : Family) (gp : PairGraph G)
    (degree : ∀ x : Fin 13, deg G x ≤ 2)
    (Λ : Line → Finset (Fin 11)) (plenty : ∀ L ∈ G, 3 ≤ (Λ L).card) :
    ∃ c : Line → Fin 11, (∀ L ∈ G, c L ∈ Λ L) ∧
      ∀ L ∈ G, ∀ M ∈ G, L ≠ M → (L ∩ M).Nonempty → c L ≠ c M := by
  classical
  have large (L : Line) (l : L ∈ G) : (G.filter (adjacent L)).card < (Λ L).card := by
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (gp L l)
    have eq : G.filter (adjacent {x,y}) = EFLCritical.neighbors G {x,y} := by
      ext M
      simp [adjacent,EFLCritical.neighbors,mem_erase,and_assoc,and_comm,ne_comm]
    have b := neighbors_pair (H := G) l
    have d1 := degree x
    have d2 := degree y
    have rest := plenty {x,y} l
    rw [eq]
    omega
  obtain ⟨c,mc,proper⟩ := BKW.kernel_colouring adjacent G (fun S _ => kernels S) G subset_rfl Λ large
  exact ⟨c,mc,fun L l M m ne hit => proper L l M m ⟨ne,hit⟩⟩

end EFLM34Low
