module
public import EFL13.Rank5Local.ZloTak
@[expose] public section
namespace EFLOuterFive
open Finset LL EFLA5 EFL13Rank5
variable {F : Finset Line} {L : Line}
theorem degree_five_cover {M0 : Finset Line} (g : Space F) (lf : L ∈ F) (five : L.card = 5)
    (short : ∀ M ∈ F, M ≠ L → M.card ≤ 4) (degrees : ∀ x ∉ L, d F L x ≤ 5)
    (sub : M0 ⊆ Out F L) (matchR : ∀ M ∈ M0, ∀ N ∈ M0, M ≠ N → Disjoint M N)
    (covers : ∀ x ∉ L, d F L x = 5 → x ∈ covM M0) : EFL13Completion.Colorable F := by
  classical
  have high : H67 F L = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x h
    obtain ⟨ox,hi⟩ := mem_filter.mp h
    have := degrees x (mem_sdiff.mp ox).2;omega
  have zh : Zhi F L = ∅ := by simp [Zhi,high]
  have zl : Zlo F L M0 = ∅ := by
    by_cases unused : 0 < EFLA5.u F L
    · simp only [Zlo,ite_eq_left unused]
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨xt,no⟩ := mem_sdiff.mp hx
      simp only [T,ite_eq_left unused,mem_filter,mem_sdiff] at xt
      exact no (covers x xt.1.2 xt.2.2.1)
    · simp [Zlo,unused]
  have pr : PrRule F L M0 = ∅ := by simp [PrRule,zh,zl]
  apply EFLZlo.a4_zlo g lf five short (by rw [high];decide) sub matchR
  intro obstacle
  rcases obstacle with ⟨⟨a,x⟩,em,bad⟩ | ⟨e,em,_⟩
  · have real := (mem_sdiff.mp em).1
    obtain ⟨al,xo,_⟩ := mem_E.mp real
    have budget := left_budget5 g lf five al
    have existsCross : 0 < BKW.degL (E F L) a := card_pos.mpr ⟨(a,x),mem_filter.mpr ⟨real,rfl⟩⟩
    have anc : r F L a ≤ 3 := by omega
    have d5 := degrees x xo
    have inc : o F L x ≤ d F L x := Nat.le_add_left _ _
    have dx : d F L x ≤ 4 + xc M0 x := by
      by_cases eq : d F L x = 5
      · simp [xc,covers x xo eq,eq]
      · omega
    simp [pr,pa,qx] at bad
    omega
  · simp [pr] at em
end EFLOuterFive
