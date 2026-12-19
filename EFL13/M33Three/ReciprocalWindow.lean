module
public import EFL13.M33Three.ReciprocalEqual
public import EFL13.M33Three.ReciprocalFinish
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion Finset NineSplit
variable {Q : Family}
set_option maxHeartbeats 3200000
def remaining60 : List Shape60 :=
  [(6,5,4,7),(6,6,4,6),(5,5,5,7),(6,5,5,6),(6,6,5,5),(6,6,6,4)]

theorem full20 (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 20) :
    tri (completion Q) = tri Q ∧ count (completion Q) 3 = 20 ∧
    Linear (completion Q) ∧ (∀ M ∈ completion Q, 2 ≤ M.card) ∧
    ∀ M ∈ completion Q, M.card ≤ 3 := by
  have eq : tri (completion Q) = tri Q := by
    refine Subset.antisymm ?_ (filter_subset_filter _ (subset_completion Q))
    intro M h
    obtain ⟨m,c⟩ := mem_filter.mp h
    rcases mem_union.mp m with old|new
    · exact mem_filter.mpr ⟨old,c⟩
    have := (mem_missing.mp new).1
    omega
  refine ⟨eq,?_,linear_completion lin,length_completion sz,?_⟩
  · change (tri (completion Q)).card = 20
    rw [eq]
    exact t
  intro M h
  rcases mem_union.mp h with orig|new
  · exact cap _ orig
  have := (mem_missing.mp new).1
  omega

theorem equality20 (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 20)
    (bound : ∀ T ∈ tri Q, 39 ≤ weight60 Q T) : Colorable Q := by
  obtain ⟨eq,h,li,sm,top⟩ := full20 lin sz cap t
  apply of_completion
  apply equal60 li (covers_completion _) sm top h
  simpa only [weight60,degree,eq] using bound

theorem window20 (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 20) :
    Colorable Q ∨ ∃ T a b c, Centre60 Q T a b c ∧
      (degree Q a,degree Q b,degree Q c,(away Q T).card) ∈ remaining60 ∧
      (∀ U ∈ tri Q, weight60 Q T ≤ weight60 Q U) ∧ ¬ NineCore Q T := by
  by_cases col : Colorable Q
  · exact Or.inl col
  have pos : 0 < (tri Q).card := by change 0 < count Q 3; omega
  obtain ⟨T,ht,best⟩ := exists_min_image (tri Q) (weight60 Q) (card_pos.mp pos)
  have small : weight60 Q T < 39 :=
    lt_of_not_ge (fun h => col (equality20 lin sz cap t (fun U u => h.trans (best U u))))
  obtain ⟨a,b,c,ab,ac,bc,e,lo,hi⟩ := ordered60 ht
  have d : 0 < degree Q c := card_pos.mpr ⟨T,mem_filter.mpr ⟨ht,by simp [e]⟩⟩
  have z := hits_exact lin ht
  have sum3 (f : Fin 13 → ℕ) : (∑ x ∈ T, f x) = f a + f b + f c := by
    simp [e,ab,ac,bc,Nat.add_assoc]
  unfold weight60 at small
  rw [sum3] at small z
  have h : Centre60 Q T a b c :=
    ⟨ht,ab,ac,bc,e,⟨lo,hi⟩,d,degree_le_six lin a,by rw [t];omega,z⟩
  have bd := h.twenty t
  refine Or.inr ⟨T,a,b,c,h,?_,best,fun nine =>
    col (wide_finish lin sz cap h (bd.1.trans hi) bd.2.1 nine)⟩
  have m := h.classified (by omega) (by omega)
  rw [t] at m
  change _ ∈ (5,5,4,8) :: remaining60 at m
  apply (List.mem_cons.mp m).resolve_left
  intro eq
  obtain ⟨i,j,k,_⟩ := (show degree Q a = 5 ∧ degree Q b = 5 ∧ degree Q c = 4 ∧
    (away Q T).card = 8 by simpa only [Prod.mk.injEq] using eq)
  rw [i,j,k] at small
  omega
end EFL13M33Three.Outside
