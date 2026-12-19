module
public import EFL13.M33Three.ReciprocalFive
public import EFL13.M33Three.FourRepairRows
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset Outside FourRepair
set_option maxHeartbeats 3200000
variable {Q : Family}

theorem conflicts60 (H : Family) {M : Line} (m : M ∈ H) :
    (H.filter (LL.Conf M)).card + M.card ≤ ∑ x ∈ M, (through H x).card := by
  have sub : H.filter (LL.Conf M) ⊆ M.biUnion (fun x => (through H x).erase M) := by
    intro N n
    obtain ⟨h,ne,d⟩ := mem_filter.mp n
    obtain ⟨x,a,b⟩ := not_disjoint_iff.mp d
    exact mem_biUnion.mpr ⟨x,a,mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨h,b⟩⟩⟩
  have bd := (card_le_card sub).trans card_biUnion_le
  have eq (x) (hx : x ∈ M) : ((through H x).erase M).card + 1 = (through H x).card :=
    card_erase_add_one (mem_filter.mpr ⟨m,hx⟩)
  rw [← sum_congr (rfl : M = M) eq,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  exact Nat.add_le_add_right bd _

theorem triple60 (score : ∀ M ∈ tri Q, (∑ x ∈ M, degree Q x) ≤ 14) :
    ∃ g : Ink60, Proper (tri Q) g ∧ ∀ M ∈ tri Q, g M ≠ 12 := by
  let S : Line := univ.erase 12
  have size : S.card = 12 := by decide
  have bd (M) (m : M ∈ tri Q) (_ : M ∉ (∅ : Family)) :
      ((tri Q).filter (LL.Conf M)).card < S.card := by
    have le := (conflicts60 _ m).trans (score M m)
    rw [(mem_filter.mp m).2] at le
    omega
  obtain ⟨g,_,low,ok⟩ := LL.greedy (tri Q) ∅ (fun _ => 0) S bd (by simp)
  refine ⟨g,?_,fun M m => (mem_erase.mp (low M m (notMem_empty _))).1⟩
  exact fun M m N n ne h => ok _ m _ n ⟨ne,not_disjoint_iff.mpr (by
    obtain ⟨x,v⟩ := h
    exact ⟨x,mem_inter.mp v⟩)⟩

theorem incidence60 (lin : Linear Q) (cov : Covers Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 3) (x : Fin 13) :
    (through Q x).card + degree Q x ≤ 12 := by
  have sub : through Q x ⊆ through (tri Q) x ∪ (adj Q x).image (fun y => ({x,y} : Line)) := by
    intro M h
    obtain ⟨m,xm⟩ := mem_filter.mp h
    by_cases three : M.card = 3
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨m,three⟩,xm⟩)
    have two : M.card = 2 := by have := sz M m; have := cap M m; omega
    obtain ⟨y,hy⟩ := card_eq_one.mp (show (M.erase x).card = 1 by rw [card_erase_of_mem xm,two])
    have ne := (mem_erase.mp (show y ∈ M.erase x by rw [hy];simp)).1
    have eq : ({x,y} : Line) = M := by rw [← hy,insert_erase xm]
    exact mem_union_right _ (mem_image.mpr ⟨y,adj_iff.mpr ⟨ne.symm,eq.symm ▸ m⟩,eq⟩)
  have bd := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  change (through Q x).card ≤ degree Q x + (adj Q x).card at bd
  have := adj_size lin cov cap x
  omega

theorem join60 (lin : Linear Q) (cov : Covers Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 3)
    (score : ∀ M ∈ tri Q, (∑ x ∈ M, degree Q x) ≤ 14)
    {L : Line} (five : L.card = 5) (sm : ∀ x ∈ L, degree Q x ≤ 4)
    (rest : ∀ M ∈ Q, M.card = 2 → M ∉ L.powersetCard 2 → ∀ x ∈ M, 5 ≤ degree Q x) :
    Colorable Q := by
  obtain ⟨g,ok,miss⟩ := triple60 score
  obtain ⟨f,good⟩ := clique60 five g ok miss sm
  let H := tri Q ∪ L.powersetCard 2
  have bd (M) (m : M ∈ Q) (n : M ∉ H) : (Q.filter (LL.Conf M)).card < (univ : Line).card := by
    have two : M.card = 2 := by
      have ne : M.card ≠ 3 := fun t => n (mem_union_left _ (mem_filter.mpr ⟨m,t⟩))
      have := sz M m
      have := cap M m
      omega
    have bound (x) (h : x ∈ M) : (through Q x).card ≤ 7 := by
      have := rest M m two (fun u => n (mem_union_right _ u)) x h
      have := incidence60 lin cov sz cap x
      omega
    have le := (conflicts60 _ m).trans (sum_le_sum bound)
    rw [sum_const,smul_eq_mul,two] at le
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨c,_,_,valid⟩ := LL.greedy Q H f univ bd (fun M _ N _ h k e =>
    good M h N k e.1 (by
      obtain ⟨x,u,v⟩ := not_disjoint_iff.mp e.2
      exact ⟨x,mem_inter.mpr ⟨u,v⟩⟩))
  refine ⟨fun M => c M.val,?_⟩
  intro M N ne hit
  exact valid _ M.property _ N.property ⟨fun e => ne (Subtype.ext e),not_disjoint_iff.mpr hit⟩
end EFL13M33Three.NineSplit
