module
public import EFL13.M33Three.FiveExtraFour
public import EFL13.M33Three.FiveExtraHall
public import EFL13.M33Three.FiveExtraUpper

@[expose] public section
namespace EFL13M33Three.Vacancy
open LL Finset EFL13Completion
variable {G : Board} {U : Line} {I J : Type} [Fintype I] [Fintype J]
    {M : J → Line} {c : J → Shade}


theorem Pool.oneFive (P : Pool G U 5 M c) (few : Fintype.card J ≤ 4)
    (one : Fintype.card I = 1) : Plan I G U M c := by
  classical
  let V (x : ↥U) := fibre G x.val
  have off (b) : ∃ x, b ∉ V x := by
    obtain ⟨x,hx,t⟩ := P.thin b
    exact ⟨⟨x,hx⟩,fun h => t (mem_filter.mp h).2⟩
  obtain ⟨f,safe,row,diff⟩ := twoRows V (by simpa using P.three)
    (fun z => P.wide _ z.property) off (show Fintype.card I ≤ 2 by omega)
  let A (j) := allowed (G \ taken f) (M j) (c j)
  have pick : ∃ h : J → Cell, Function.Injective h ∧ ∀ j, h j ∈ A j := by
    apply (all_card_le_biUnion_card_iff_existsInjective' A).mp
    intro T
    rcases T.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · simp
    apply (card_le_univ T).trans
    apply le_trans _ (card_le_card (subset_biUnion_of_mem A hj))
    have l := P.room f j
    simp only [one,show (1:ℕ) ≠ 0 by decide,ite_false] at l
    have := P.shade j
    unfold A
    omega
  obtain ⟨h,hi,ok⟩ := pick
  exact ⟨f,h,fun i x => (mem_filter.mp (safe i x)).2,row,diff,hi,ok⟩

variable {F : Finset Line} {L : Line} {C : Line → Fin 13}

theorem Sparse.fiveExact (S : Sparse F L) (five : (outer F L).card = 5)
    (many : 8 ≤ EFL13Geometry.count F 3) : Colorable F := by
  have rows := S.rowCount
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
  
  have limit := S.budget
  by_cases fit : Fits (outer F L).card (emptyA F L).card (singleA F L).card
  · exact S.fivePlus five.ge (by omega) fit
  unfold Fits at fit
  obtain ⟨U,C,P⟩ := S.top five.ge (by omega) (S.crossing (by omega))
  obtain ⟨G,D⟩ := P.trimSparse S
  obtain ⟨N,c,A⟩ := P.singles
  have B := A.poolSparse D P S
  rw [five] at B
  have inside (z) (hz : z ∈ G) : z.1 ∈ ext L := mem_sdiff.mpr ⟨mem_univ _,(D.safe z hz).1⟩
  have small (x) (hx : x ∈ ext L) : (fibre G x).card ≤ 4 := by
    rw [D.size x hx]
    have := S.localBound x hx
    split <;> omega
  have ez : ∀ a ∈ emptyA F L, ∀ z ∈ G, usable F L C a z := by
    intro a ha z hz
    obtain ⟨al,zero⟩ := mem_filter.mp ha
    apply D.canSparse P S a al z hz
    intro M h
    exact ((card_pos.mpr ⟨M,h⟩ : 0 < (thru (Anc F L) a).card).ne' zero).elim
  have sz : ∀ j : Single F L, ∀ z ∈ allowed G (N j) (c j), usable F L C j.val z := by
    intro j z hz
    obtain ⟨safe,notOn,notSame⟩ := mem_filter.mp hz
    apply D.canSparse P S j.val (mem_filter.mp j.property).1 z safe
    intro M h
    rw [A.row,mem_singleton] at h
    subst M
    refine ⟨notOn,fun eq => ?_⟩
    rw [A.colour] at eq
    exact notSame (Fin.ext (congrArg (fun t : Fin 13 => t.val) eq.symm))

  have priv : ∀ i j, 5 ≤ (missed G (c i)).card → c i = c j → i=j := by
    intro j k six eq
    have sub : ({N j,N k} : Finset Line) ⊆ Anc F L :=
      insert_subset_iff.mpr ⟨(A.mem j).1,singleton_subset_iff.mpr (A.mem k).1⟩
    have le := D.shadeBudgetSparse P S _ sub (c j) (by
      intro M m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl
      · exact A.colour j
      · rw [A.colour,eq])
    have same : N j = N k := by
      by_contra ne
      rw [card_pair ne] at le
      omega
    apply Subtype.ext
    have size := (S.anc (A.mem j).1).2.1
    apply card_le_one.mp size.le
    · exact mem_inter.mpr ⟨(A.mem j).2,(mem_filter.mp j.property).1⟩
    · rw [same]
      exact mem_inter.mpr ⟨(A.mem k).2,(mem_filter.mp k.property).1⟩

  have extend (plan : Plan ↥(emptyA F L) G U N c) : Colorable F := by
    obtain ⟨_,patch⟩ := patching plan B.three ez sz
    exact patch.complete S.g S.hl S.five P.paint
  rcases (by omega : (emptyA F L).card = 1 ∨ (emptyA F L).card = 2 ∨
    ((emptyA F L).card = 4 ∧ (singleA F L).card = 0)) with h|h|⟨h,z⟩
  · exact extend (B.oneFive (by rw [Fintype.card_coe];omega) (by simpa using h))
  · exact extend (B.tight (by rw [Fintype.card_coe];omega) priv (by simpa using h))
  · have R := fourRows (emptyA F L) S.eight B.three inside small B.wide B.thin
      (.inr (.inl ⟨h.le,by rw [B.total]⟩))
    obtain ⟨_,patch⟩ := joinRows B R (.inl z) ez sz
    exact patch.complete S.g S.hl S.five P.paint

theorem fiveToSeven (g : Space F) (hl : L ∈ F) (five : L.card=5)
    (cap : ∀ M ∈ F, M ≠ L → M.card ≤ 3) (many : 8 ≤ EFL13Geometry.count F 3)
    (lo : 5 ≤ (outer F L).card) (hi : (outer F L).card ≤ 7) : Colorable F := by
  rcases lo.eq_or_lt with h|h
  · exact Sparse.fiveExact ⟨g,hl,five,cap⟩ h.symm many
  exact sixSeven g hl five cap many h hi

end EFL13M33Three.Vacancy
