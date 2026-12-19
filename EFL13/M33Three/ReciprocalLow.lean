module
public import EFL13.M33Three.ReciprocalPairBudget
public import EFL13.M33Three.ReciprocalList
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Finset
variable {Q : Family}
set_option maxHeartbeats 4800000
def upper18 (Q : Family) : Line := univ.filter (fun x => 4 ≤ degree Q x)
theorem upper18_iff {p : Fin 13} : p ∈ upper18 Q ↔ 4 ≤ degree Q p := by simp [upper18]
def narrow18 (Q : Family) : Prop :=
  ∀ T ∈ tri Q, T ⊆ upper18 Q → ∀ x ∈ T, degree Q x ≤ 4

theorem pivot18 (lin : Linear Q) (t : count Q 3 = 18) (n : narrow18 Q) :
    ∃ p, degree Q p = 6 := by
  obtain ⟨T,a,b,c,h⟩ := choose60 lin (by omega)
  have key := h.classified (by omega) (by omega)
  have five : 5 ≤ degree Q a ∧ (degree Q c ≤ 3 → degree Q a = 6) := by
    rw [t] at key
    simp only [allowed60,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at key
    omega
  refine ⟨a,five.2 ?_⟩
  by_contra! big
  have sub : T ⊆ upper18 Q := by
    intro x m
    have := h.sorted
    simp only [h.shape,mem_insert,mem_singleton] at m
    apply upper18_iff.mpr
    rcases m with rfl|rfl|rfl <;> omega
  have := n T h.mem sub a (by simp [h.shape])
  omega

theorem upper18_cap (lin : Linear Q) (t : count Q 3 = 18) (n : narrow18 Q) :
    (upper18 Q).card ≤ 7 := by
  obtain ⟨p,hp⟩ := pivot18 lin t n
  let S := (tri Q).filter (p ∈ ·)
  let f := fun T : Line => T \ upper18 Q
  have one (T) (m : T ∈ S) : 1 ≤ (f T).card := by
    obtain ⟨ht,pt⟩ := mem_filter.mp m
    have ne : ¬ T ⊆ upper18 Q := by intro h;have := n T ht h p pt;omega
    obtain ⟨x,xt,low⟩ := not_subset.mp ne
    exact card_pos.mpr ⟨x,mem_sdiff.mpr ⟨xt,low⟩⟩
  have dis (T) (m : T ∈ S) (U) (j : U ∈ S) (ne : T ≠ U) : Disjoint (f T) (f U) := by
    have sub (M) : f M ⊆ M.erase p := by
      intro x u
      obtain ⟨a,b⟩ := mem_sdiff.mp u
      exact mem_erase.mpr ⟨by rintro rfl;exact b (upper18_iff.mpr (by omega)),a⟩
    exact Disjoint.mono (sub T) (sub U)
      (EFL13M33Three.punctured_disjoint lin p (mem_filter.mp (mem_filter.mp m).1).1
        (mem_filter.mp (mem_filter.mp j).1).1 (mem_filter.mp m).2 (mem_filter.mp j).2 ne)
  have sub : S.biUnion f ⊆ (upper18 Q)ᶜ := by
    intro x u
    obtain ⟨T,_,b⟩ := mem_biUnion.mp u
    exact mem_compl.mpr (mem_sdiff.mp b).2
  have bd := card_le_card sub
  rw [card_biUnion dis,card_compl,Fintype.card_fin] at bd
  have b := (sum_le_sum one).trans bd
  rw [sum_const,smul_eq_mul] at b
  change S.card = 6 at hp
  omega

theorem upper18_mass (t : count Q 3 = 18) :
    15 + 3 * (upper18 Q).card ≤ ∑ x ∈ upper18 Q, degree Q x := by
  have total : ∑ x : Fin 13, degree Q x = 54 := by
    have size (T) (m : T ∈ tri Q) : T.card = 3 := (mem_filter.mp m).2
    rw [incidence]
    simp only [univ_inter]
    rw [sum_congr rfl size,sum_const,smul_eq_mul]
    change (tri Q).card = 18 at t
    rw [t]
  have low (x) (m : x ∈ (upper18 Q)ᶜ) : degree Q x ≤ 3 := by
    simp only [mem_compl,upper18_iff] at m
    omega
  have lo := sum_le_sum low
  rw [sum_const,smul_eq_mul,card_compl,Fintype.card_fin] at lo
  have split := sum_add_sum_compl (upper18 Q) (degree Q)
  have bd : (upper18 Q).card ≤ 13 := by simpa using card_le_univ (upper18 Q)
  omega
end EFL13M33Three.Outside
