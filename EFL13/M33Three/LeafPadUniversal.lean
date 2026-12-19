module
public import EFL13.M33Three.LeafPadClose
public import EFL13.M33Three.TwinFanWide
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}

open EFL13M33Three.Outside.Regular.TwinFan
variable {F : Line}

theorem mixedBound (lin : Linear Q) (pl : Plane Q F) :
    (mixed Q F).card ≤ ∑ x ∈ F, (degree Q x - 3) := by
  let R := tri Q \ frame Q F
  have sub : mixed Q F ⊆ R := by
    intro T ht
    obtain ⟨m,n⟩ := mem_filter.mp ht
    refine mem_sdiff.mpr ⟨m,?_⟩
    intro h
    rw [inter_eq_right.mpr (mem_filter.mp h).2,(mem_filter.mp m).2] at n
    contradiction
  have eq : tri (mixed Q F) = mixed Q F :=
    filter_true_of_mem (fun T h => (mem_filter.mp (mem_filter.mp h).1).2)
  have bound (x) (hx : x ∈ F) : degree (mixed Q F) x ≤ degree Q x - 3 := by
    have d := remainder (Q:=Q) (F:=F) x
    rw [(frameInfo lin pl).2 x hx] at d
    unfold degree
    rw [eq]
    apply le_trans (card_le_card (filter_subset_filter _ sub))
    change Walk.d (tri Q \ frame Q F) x ≤ degree Q x - 3
    omega
  have h := sum_le_sum bound
  have one (T) (ht : T ∈ mixed Q F) : (F ∩ T).card = 1 := (mem_filter.mp ht).2
  rw [incidence,eq,sum_congr rfl one,sum_const,smul_eq_mul,mul_one] at h
  exact h

theorem planeWide (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (pl : Plane Q F) (budget : (∑ x ∈ F, (degree Q x - 3)) ≤ 2) : Colorable Q := by
  apply TwinFan.wide lin sz cap pl.1 _ ((mixedBound lin pl).trans budget)
  intro T ht
  by_cases n : T ∈ frame Q F
  · obtain ⟨m,i⟩ := mem_filter.mp n
    right; rw [inter_eq_right.mpr i]; exact (mem_filter.mp m).2
  exact .inl (meetsOnce lin pl ht n)

theorem planeEleven (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ x, degree Q x ≤ 4) (sep : apart Q) (pl : Plane Q F) :
    Colorable Q := by
  apply planeWide lin sz cap pl
  have point (x) (_ : x ∈ F) : degree Q x - 3 = if degree Q x = 4 then 1 else 0 := by
    have := top x
    split <;> omega
  rw [sum_congr rfl point,← card_filter]
  exact (card_le_card (filter_subset_filter _ (subset_univ F))).trans (twoMax sep t)

end Pad
end EFL13M33Three.Outside.Regular.Leaf
