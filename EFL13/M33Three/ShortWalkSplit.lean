module
public import EFL13.M33Three.ShortWalkCross
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset EFLF3
variable {Q S : Family}

def high (Q : Family) := univ.filter fun p => degree Q p = 3

theorem mass (low : ∀ p, 2 ≤ degree Q p) (top : ∀ p, degree Q p ≤ 3) :
    26 + (high Q).card = 3 * count Q 3 := by
  have total : ∑ p : P, degree Q p = count Q 3 * 3 := by
    rw [incidence]
    simp only [univ_inter]
    have three (T : Line) (ht : T ∈ tri Q) : T.card = 3 := (mem_filter.mp ht).2
    rw [sum_congr rfl three,sum_const,smul_eq_mul]
    rfl
  have eq (p : P) (_ : p ∈ univ) : degree Q p = 2 + if degree Q p = 3 then 1 else 0 := by
    have := low p
    have := top p
    split <;> omega
  rw [sum_congr rfl eq,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  unfold high
  rw [card_filter]
  rw [Nat.mul_comm 3]
  exact total

theorem core (top : ∀ p, degree Q p ≤ 3) (bad : ¬ Six (tri Q)) :
    ∃ S ⊆ tri Q, S.Nonempty ∧ ∀ p ∈ S.biUnion id, d S p = 3 := by
  have fail : ¬ Degenerate 5 (tri Q) := fun h => bad (colour_of_degenerate h)
  unfold Degenerate at fail
  push Not at fail
  obtain ⟨S,sub,non,big⟩ := fail
  refine ⟨S,sub,non,?_⟩
  have le (p : P) : d S p ≤ 3 :=
    (card_le_card (filter_subset_filter (p ∈ ·) sub)).trans (top p)
  intro p hp
  obtain ⟨T,st,pt⟩ := mem_biUnion.mp hp
  change p ∈ T at pt
  let f := fun y => (atPt S y).erase T
  have within : nbrs S T ⊆ T.biUnion f := by
    intro L ht
    obtain ⟨sl,ne,y,hy⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨y,(mem_inter.mp hy).1,
      mem_erase.mpr ⟨ne,mem_filter.mpr ⟨sl,(mem_inter.mp hy).2⟩⟩⟩
  have eq (y) (hy : y ∈ T) : (f y).card = d S y - 1 :=
    card_erase_of_mem (mem_filter.mpr ⟨st,hy⟩)
  have tail := sum_le_sum (s:=T.erase p) (f:=fun y => (f y).card) (g:=fun _ => 2)
    (fun y hy => by rw [eq y (mem_erase.mp hy).2]; have := le y; omega)
  rw [sum_const,smul_eq_mul,card_erase_of_mem pt,(mem_filter.mp (sub st)).2] at tail
  have n := (card_le_card within).trans card_biUnion_le
  rw [← add_sum_erase _ _ pt,eq p pt] at n
  have := big T st
  have := le p
  omega

theorem islands (lin : Linear Q) (low : ∀ p, 2 ≤ degree Q p) (top : ∀ p, degree Q p ≤ 3)
    (hi : count Q 3 ≤ 12) (bad : ¬ Six (tri Q)) :
    (high Q).card = 7 ∧ ∀ T ∈ tri Q, T ⊆ high Q ∨ T ⊆ (high Q)ᶜ := by
  obtain ⟨S,sub,non,full⟩ := core top bad
  let F : Line := S.biUnion id
  have active (p) (hp : p ∈ F) : degree Q p = 3 ∧ support Q p ⊆ F := by
    have le : (atPt S p).card = 3 := full p hp
    have incl : atPt S p ⊆ atPt (tri Q) p := filter_subset_filter _ sub
    have equal := eq_of_subset_of_card_le incl ((top p).trans le.ge)
    rw [equal] at le
    refine ⟨le,?_⟩
    intro x hx
    obtain ⟨T,ht,xt⟩ := mem_biUnion.mp hx
    change T ∈ atPt (tri Q) p at ht
    rw [← equal] at ht
    exact mem_biUnion.mpr ⟨T,(mem_filter.mp ht).1,xt⟩
  have inside (T) (ht : T ∈ tri Q) : T ⊆ F ∨ T ⊆ Fᶜ := by
    by_cases h : ∃ p ∈ F, p ∈ T
    · obtain ⟨p,hp,pt⟩ := h
      exact .inl (fun x xt => (active p hp).2 (mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨ht,pt⟩,xt⟩))
    exact .inr (fun p pt => mem_compl.mpr (fun hp => h ⟨p,hp,pt⟩))
  obtain ⟨T,st⟩ := non
  obtain ⟨p,pt⟩ := card_pos.mp (show 0 < T.card by rw [(mem_filter.mp (sub st)).2]; decide)
  obtain ⟨dp,incl⟩ := active p (mem_biUnion.mpr ⟨T,st,pt⟩)
  have seven := card_le_card incl
  rw [support_size lin p (by omega),dp] at seven
  have outside (x) (hx : x ∈ Fᶜ) : degree Q x = 2 := by
    have incl' : support Q x ⊆ Fᶜ := by
      intro y hy
      obtain ⟨U,hu,yu⟩ := mem_biUnion.mp hy
      obtain ⟨ut,xu⟩ := mem_filter.mp hu
      exact ((inside U ut).resolve_left (fun f => mem_compl.mp hx (f xu))) yu
    have := low x
    have cnt := card_le_card incl'
    rw [support_size lin x (by omega),card_compl,Fintype.card_fin] at cnt
    omega
  have eq : high Q = F := by
    ext x
    simp only [high,mem_filter,mem_univ,true_and]
    exact ⟨fun h => by by_contra n; have := outside x (mem_compl.mpr n); omega,
      fun h => (active x h).1⟩
  have n := mass low top
  rw [eq] at n ⊢
  refine ⟨?_,inside⟩
  obtain ⟨z,_,nz⟩ := exists_mem_notMem_of_card_lt_card
    (show F.card < (univ : Line).card by rw [card_univ,Fintype.card_fin]; omega)
  have dz := outside z (mem_compl.mpr nz)
  have incl' : support Q z ⊆ Fᶜ := by
    intro y hy
    obtain ⟨U,hu,yu⟩ := mem_biUnion.mp hy
    obtain ⟨ut,zu⟩ := mem_filter.mp hu
    exact ((inside U ut).resolve_left (fun f => nz (f zu))) yu
  have cnt := card_le_card incl'
  rw [support_size lin z (by omega),card_compl,Fintype.card_fin] at cnt
  omega
end EFL13M33Three.Outside.Regular.Walk
