module
public import EFL13.M33Three.AlmostEnergy
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q : Family}
def Pivot (Q : Family) : Prop :=
  ∃ T ∈ tri Q, (away Q T).card ≤ 5 ∧
    ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ 4 ≤ degree Q p ∧ 3 ≤ degree Q q

theorem pivot (lin : Linear Q) (t : count Q 3 = 13) (e : 121 ≤ energy Q)
    (link : SkewLink Q 3) : Pivot Q := by
  have far (T) (ht : T ∈ tri Q) (score : 10 ≤ ∑ v ∈ T, degree Q v) :
      (away Q T).card ≤ 5 := by
    have := hits_exact lin ht
    omega
  by_cases high : ∃ p, degree Q p = 6
  · obtain ⟨p,hp⟩ := high
    obtain ⟨_,_,u,_,v,_,uv,du,dv⟩ := link
    obtain ⟨q,ne,dq⟩ : ∃ q, p ≠ q ∧ 3 ≤ degree Q q := by
      by_cases eq : p = u
      · exact ⟨v,eq.symm ▸ uv,dv⟩
      exact ⟨u,eq,du.le⟩
    have all : support Q p = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [support_size lin p (by omega),hp,card_univ,Fintype.card_fin])
    obtain ⟨T,ht,qt⟩ := mem_biUnion.mp (show q ∈ support Q p by rw [all]; simp)
    obtain ⟨tq,pt⟩ := mem_filter.mp ht
    refine ⟨T,tq,far T tq ?_,p,pt,q,qt,ne,by omega,dq⟩
    have q' : q ∈ T.erase p := mem_erase.mpr ⟨ne.symm,qt⟩
    have bound (z) (hz : z ∈ (T.erase p).erase q) : 1 ≤ degree Q z :=
      card_pos.mpr ⟨T,mem_filter.mpr ⟨tq,(mem_erase.mp (mem_erase.mp hz).2).2⟩⟩
    have one := sum_le_sum bound
    rw [sum_const,smul_eq_mul,card_erase_of_mem q',card_erase_of_mem pt,(mem_filter.mp tq).2] at one
    rw [← add_sum_erase _ _ pt,← add_sum_erase _ _ q']
    omega
  push Not at high
  obtain ⟨T,ht,score⟩ : ∃ T ∈ tri Q, 10 ≤ ∑ v ∈ T, degree Q v := by
    by_contra! no
    have le := sum_le_sum (s:=tri Q) (fun T ht => Nat.le_of_lt_succ (no T ht))
    change (tri Q).card = 13 at t
    rw [all_scores,sum_const,smul_eq_mul,t] at le
    unfold energy at e
    omega
  obtain ⟨p,pt,dp⟩ : ∃ p ∈ T, 4 ≤ degree Q p := by
    by_contra! no
    have le := sum_le_sum (s:=T) (fun p pt => Nat.le_of_lt_succ (no p pt))
    rw [sum_const,smul_eq_mul,(mem_filter.mp ht).2] at le
    omega
  refine ⟨T,ht,far T ht score,p,pt,?_⟩
  by_contra! no
  have small (q) (hq : q ∈ T.erase p) : degree Q q ≤ 2 :=
    Nat.le_of_lt_succ (no q (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm dp)
  have le := sum_le_sum small
  rw [sum_const,smul_eq_mul,card_erase_of_mem pt,(mem_filter.mp ht).2] at le
  rw [← add_sum_erase _ _ pt] at score
  have := degree_le_six lin p
  have := high p
  omega

theorem reduce_pivot (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (solve : 121 ≤ energy Q → Pivot Q → Colorable Q) : Colorable Q :=
  reduce_heavy lin sz cov cap t fun link e => solve e (pivot lin t e link)
end EFL13M33Three.Outside.Regular
