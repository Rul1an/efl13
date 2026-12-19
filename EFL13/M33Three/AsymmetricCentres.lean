module
public import EFL13.M33Three.TwoTripleCentres
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Finset

/-- An oriented pair on one triple, with unequal degree thresholds. -/
def SkewLink (Q : Family) (k : ℕ) : Prop :=
  ∃ T ∈ tri Q, ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ k < degree Q p ∧ k ≤ degree Q q

theorem skew_bound {Q : Family} (lin : Linear Q) (k : ℕ)
    (hi : ∃ p, k < degree Q p) (none : ¬ SkewLink Q k) :
    ∃ h l s : ℕ, 1 ≤ h ∧ 2*(k+1) ≤ l ∧ h+l ≤ 13 ∧
      s ≤ 6*h ∧ 2*s+l ≤ l*k ∧ 3*count Q 3 + l ≤ s+(13-h)*k := by
  let H := highPoints Q k
  let L : Line := univ.filter (fun x => degree Q x < k)
  have high {x} : x ∈ H ↔ k < degree Q x := by simp [H,highPoints]
  have low {x} : x ∈ L ↔ degree Q x < k := by simp [L]
  have sub : L ⊆ Hᶜ := by
    intro x hx
    exact mem_compl.mpr (fun hm => (Nat.lt_asymm (low.mp hx)) (high.mp hm))
  have card : Hᶜ.card = 13 - H.card := by rw [Finset.card_compl]; rfl
  have hc : H.card ≤ 13 := card_le_univ _
  have lc := card_le_card sub
  rw [card] at lc
  have mates {T : Line} (ht : T ∈ tri Q) {p : Fin 13} (hp : p ∈ H) (pt : p ∈ T) :
      T.erase p ⊆ L := by
    intro x hx
    obtain ⟨ne,xt⟩ := mem_erase.mp hx
    exact low.mpr (lt_of_not_ge (fun bad => none ⟨T,ht,p,pt,x,xt,ne.symm,high.mp hp,bad⟩))
  obtain ⟨p,hp⟩ := hi
  have pos := card_pos.mpr (show H.Nonempty from ⟨p,high.mpr hp⟩)
  have star : 2 * degree Q p ≤ L.card := by
    let S := (tri Q).filter (p ∈ ·)
    have size (T) (ht : T ∈ S) : (T.erase p).card = 2 := by
      obtain ⟨h,m⟩ := mem_filter.mp ht
      rw [card_erase_of_mem m,(mem_filter.mp h).2]
    have dis (T) (h : T ∈ S) (U) (j : U ∈ S) (ne : T ≠ U) : Disjoint (T.erase p) (U.erase p) :=
      EFL13M33Three.punctured_disjoint lin p (mem_filter.mp (mem_filter.mp h).1).1
        (mem_filter.mp (mem_filter.mp j).1).1 (mem_filter.mp h).2 (mem_filter.mp j).2 ne
    have incl : S.biUnion (fun T => T.erase p) ⊆ L := by
      intro x hx
      obtain ⟨T,ht,xt⟩ := mem_biUnion.mp hx
      exact mates (mem_filter.mp ht).1 (high.mpr hp) (mem_filter.mp ht).2 xt
    have b := card_le_card incl
    rw [card_biUnion dis, sum_congr rfl size, sum_const, smul_eq_mul] at b
    simpa only [degree,S,Nat.mul_comm] using b
  have noHH : ¬ Linked Q k := by
    rintro ⟨T,ht,a,ha,b,hb,ab,da,db⟩
    exact none ⟨T,ht,a,ha,b,hb,ab,da,db.le⟩
  have facts := high_point_bounds lin k noHH
  have cost : 2 * (∑ x ∈ H, degree Q x) ≤ ∑ x ∈ L, degree Q x := by
    rw [incidence,incidence,mul_sum]
    apply sum_le_sum
    intro T ht
    by_cases h : (H ∩ T).Nonempty
    · obtain ⟨a,ha⟩ := h
      obtain ⟨ah,at'⟩ := mem_inter.mp ha
      have inc : T.erase a ⊆ L ∩ T := fun _ hx =>
        mem_inter.mpr ⟨mates ht ah at' hx,(mem_erase.mp hx).2⟩
      have b := card_le_card inc
      rw [card_erase_of_mem at',(mem_filter.mp ht).2] at b
      have one : (H ∩ T).card ≤ 1 := facts.2.2.2.1 T ht
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]
  have small := sum_le_sum (s:=L) (f:=fun x => degree Q x + 1) (g:=fun _ => k)
    (fun x hx => low.mp hx)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at small
  have large := sum_le_sum (s:=H) (f:=degree Q) (g:=fun _ => 6) (fun x _ => degree_le_six lin x)
  simp only [sum_const,smul_eq_mul] at large
  have points : (∑ x ∈ Hᶜ, (degree Q x + if x ∈ L then 1 else 0)) ≤ ∑ _x ∈ Hᶜ, k := by
    apply sum_le_sum
    intro x hx
    split
    · exact low.mp ‹x ∈ L›
    · simpa using Nat.le_of_not_gt (fun b => mem_compl.mp hx (high.mpr b))
  have eq : Hᶜ.filter (· ∈ L) = L := by ext x; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => sub h)
  rw [sum_add_distrib,← sum_filter,eq,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,card] at points
  have total := sum_add_sum_compl H (degree Q)
  rw [facts.2.2.2.2] at total
  refine ⟨H.card,L.card,∑ x ∈ H, degree Q x,?_,?_,?_,?_,?_,?_⟩ <;> omega
theorem skew_or_cap {Q : Family} (lin : Linear Q) (k : ℕ)
    (enough : (k=3 ∧ 12 ≤ count Q 3) ∨ (k=4 ∧ 16 ≤ count Q 3) ∨ (k=5 ∧ 19 ≤ count Q 3)) :
    SkewLink Q k ∨ ∀ p, degree Q p ≤ k := by
  by_cases a : SkewLink Q k
  · exact .inl a
  right
  intro p
  by_contra! h
  obtain ⟨u,l,s,hu,hl,total,cap,cost,all⟩ := skew_bound lin k ⟨p,h⟩ a
  rcases enough with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
end EFL13M33Three.Outside
