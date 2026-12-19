module
public import EFL13.M33Three.ReciprocalTwoBatchWide17
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset
variable {Q : Family}
set_option maxHeartbeats 4200000

private theorem fanCap16 (lin : Linear Q) (p : Fin 13) (X : Line) (out : p ∉ X) :
    (∑ T ∈ (tri Q).filter (p ∈ ·), (T ∩ X).card) ≤ X.card := by
  let S := (tri Q).filter (p ∈ ·)
  let f := fun T : Line => T ∩ X
  have dis (T) (m : T ∈ S) (U) (j : U ∈ S) (ne : T ≠ U) : Disjoint (f T) (f U) := by
    have sub (M) : f M ⊆ M.erase p := by
      intro x u
      obtain ⟨a,b⟩ := mem_inter.mp u
      exact mem_erase.mpr ⟨by rintro rfl; exact out b,a⟩
    exact Disjoint.mono (sub T) (sub U)
      (EFL13M33Three.punctured_disjoint lin p (mem_filter.mp (mem_filter.mp m).1).1
        (mem_filter.mp (mem_filter.mp j).1).1 (mem_filter.mp m).2 (mem_filter.mp j).2 ne)
  have sub : S.biUnion f ⊆ X := by
    intro x u
    obtain ⟨T,_,b⟩ := mem_biUnion.mp u
    exact (mem_inter.mp b).2
  have bd := card_le_card sub
  rw [card_biUnion dis] at bd
  exact bd

private theorem noMass16 (t h l r d : ℕ) (which : (t = 15 ∧ l = r) ∨ t = 16)
    (room : h+l ≤ 13) (sub : r ≤ l) (dlo : 5*h ≤ d) (dhi : d ≤ 6*h)
    (local5 : 10 ≤ l+r) (local6 : d ≤ 5*h ∨ 12 ≤ l+r)
    (total : 3*t+l+r+4*h ≤ 52+d)
    (pair : 2*d ≤ 3*l+r+h*(h-1)) : False := by
  have cases : h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 := by omega
  rcases cases with e|e|e|e|e|e <;> rw [e] at pair <;> omega

private def smallCount16 (a b c d : ℕ) :=
  (if a ≤ d then 1 else 0) + (if b ≤ d then 1 else 0) + (if c ≤ d then 1 else 0)

private theorem test16 : ∀ a b c : Fin 7, 5 ≤ a.val → b.val ≤ a.val →
    c.val ≤ b.val → 1 ≤ c.val →
    (16 * (60/a.val + 60/b.val + 60/c.val) ≤ 780 ∨
      2 ≤ smallCount16 a.val b.val c.val 3 + smallCount16 a.val b.val c.val 2) ∧
    (15 * (60/a.val + 60/b.val + 60/c.val) ≤ 780 ∨
      2 ≤ smallCount16 a.val b.val c.val 2 + smallCount16 a.val b.val c.val 2) := by
  decide +kernel

private theorem peakBoth16 (lin : Linear Q)
    (t : count Q 3 = 15 ∨ count Q 3 = 16) (peak : ∃ x, 5 ≤ degree Q x) :
    ∃ T a b c, Centre60 Q T a b c ∧ 5 ≤ degree Q a := by
  by_contra no
  let m := if count Q 3 = 16 then 3 else 2
  have ml : 2 ≤ m := by unfold m; split <;> omega
  have mh : m ≤ 3 := by unfold m; split <;> omega
  let H : Line := univ.filter (fun p => 5 ≤ degree Q p)
  let L : Line := univ.filter (fun p => degree Q p ≤ m)
  let R : Line := univ.filter (fun p => degree Q p ≤ 2)
  have h (p) : p ∈ H ↔ 5 ≤ degree Q p := by simp [H]
  have l (p) : p ∈ L ↔ degree Q p ≤ m := by simp [L]
  have r (p) : p ∈ R ↔ degree Q p ≤ 2 := by simp [R]
  have need (T : Line) (ht : T ∈ tri Q) (x) (xt : x ∈ T) (xh : x ∈ H) :
      2 ≤ (T ∩ L).card + (T ∩ R).card := by
    obtain ⟨p,q,z,pq,pz,qz,e,lo,hi⟩ := ordered60 ht
    have pos : 1 ≤ degree Q z := card_pos.mpr ⟨T,mem_filter.mpr ⟨ht,by simp [e]⟩⟩
    have cap := degree_le_six lin p
    have top : 5 ≤ degree Q p := by
      have := (h x).mp xh
      simp only [e,mem_insert,mem_singleton] at xt
      rcases xt with rfl|rfl|rfl <;> omega
    have sum3 (f : Fin 13 → ℕ) : (∑ i ∈ T, f i) = f p + f q + f z := by
      simp [e,pq,pz,qz,Nat.add_assoc]
    have tally := hits_exact lin ht
    rw [sum3] at tally
    have forbid : ¬ count Q 3 * (60/degree Q p + 60/degree Q q + 60/degree Q z) ≤ 780 := by
      intro wt
      exact no ⟨T,p,q,z,⟨ht,pq,pz,qz,e,⟨lo,hi⟩,pos,cap,wt,tally⟩,top⟩
    have occ (X : Line) (d : ℕ) (s : ∀ i, i ∈ X ↔ degree Q i ≤ d) :
        (T ∩ X).card = smallCount16 (degree Q p) (degree Q q) (degree Q z) d := by
      have eq : T ∩ X = T.filter (fun i => degree Q i ≤ d) := by
        ext i
        simp only [mem_inter,mem_filter,s]
      rw [eq,card_filter,sum3]
      rfl
    rw [occ L m l,occ R 2 r]
    have tab := test16 ⟨degree Q p,by omega⟩ ⟨degree Q q,by omega⟩ ⟨degree Q z,by omega⟩
      top hi lo pos
    rcases t with tt|tt
    · rw [tt] at forbid
      rw [show m = 2 by simp [m,tt]]
      exact tab.2.resolve_left forbid
    rw [tt] at forbid
    rw [show m = 3 by simp [m,tt]]
    exact tab.1.resolve_left forbid
  have per (p) (hp : p ∈ H) : 2*degree Q p ≤ L.card + R.card := by
    have large := (h p).mp hp
    have left := fanCap16 lin p L (by rw [l]; omega)
    have right := fanCap16 lin p R (by rw [r]; omega)
    have s := sum_le_sum (s := (tri Q).filter (p ∈ ·))
      (fun T mT => need T (mem_filter.mp mT).1 p (mem_filter.mp mT).2 hp)
    rw [sum_const,smul_eq_mul,Nat.mul_comm,sum_add_distrib] at s
    exact s.trans (Nat.add_le_add left right)
  have local5 : 10 ≤ L.card+R.card := by
    obtain ⟨x,hx⟩ := peak
    have := per x ((h x).mpr hx)
    omega
  have local6 : (∑ p ∈ H, degree Q p) ≤ 5*H.card ∨ 12 ≤ L.card+R.card := by
    by_cases b : 12 ≤ L.card+R.card
    · exact Or.inr b
    left
    have cap (p) (m : p ∈ H) : degree Q p ≤ 5 := by have := per p m; omega
    simpa [Nat.mul_comm] using sum_le_sum cap
  have row (T) (ht : T ∈ tri Q) :
      2*(T ∩ H).card ≤ (T ∩ L).card+(T ∩ R).card+(T ∩ H).card*((T ∩ H).card-1) := by
    by_cases non : (T ∩ H).Nonempty
    · obtain ⟨x,hx⟩ := non
      have := need T ht x (mem_inter.mp hx).1 (mem_inter.mp hx).2
      have sz := card_le_card (inter_subset_left (s₁ := T) (s₂ := H))
      have c : T.card = 3 := (mem_filter.mp ht).2
      have cases : (T ∩ H).card = 0 ∨ (T ∩ H).card = 1 ∨ (T ∩ H).card = 2 ∨
          (T ∩ H).card = 3 := by omega
      rcases cases with e|e|e|e <;> rw [e] <;> omega
    simp [not_nonempty_iff_eq_empty.mp non]
  have mass (X : Line) : (∑ T ∈ tri Q, (T ∩ X).card) = ∑ p ∈ X, degree Q p := by
    rw [incidence]
    exact sum_congr rfl fun T _ => congrArg card (inter_comm T X)
  have sum := sum_le_sum row
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,mass,mass,mass] at sum
  have cost := centrePairs lin H
  have budget (p) (hp : p ∈ L) : degree Q p + (if p ∈ R then 1 else 0) ≤ 3 := by
    have := (l p).mp hp
    simp only [r]
    split <;> omega
  have sub : R ⊆ L := fun p hp => (l p).mpr (le_trans ((r p).mp hp) ml)
  have low := sum_le_sum budget
  rw [sum_add_distrib,← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    sum_const,smul_eq_mul] at low
  have small := sum_le_sum (s := R) (fun p hp => (r p).mp hp)
  rw [sum_const,smul_eq_mul] at small
  have total : ∑ p : Fin 13, degree Q p = 3*count Q 3 := by
    rw [incidence]
    simp only [univ_inter]
    have three (U : Line) (ht : U ∈ tri Q) : U.card = 3 := (mem_filter.mp ht).2
    rw [sum_congr rfl three,sum_const,smul_eq_mul,Nat.mul_comm]
    rfl
  have eq (p : Fin 13) : degree Q p + (if p ∈ L then 1 else 0) +
      (if p ∈ R then 1 else 0) + (if p ∈ H then 4 else 0) ≤
      4 + (if p ∈ H then degree Q p else 0) := by
    simp only [h,l,r]
    split_ifs <;> omega
  have e := sum_le_sum (s := univ) (fun p _ => eq p)
  simp only [sum_add_distrib,total,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at e
  have dis : Disjoint H L := disjoint_left.mpr fun p hp mp => by
    have := (l p).mp mp
    have := (h p).mp hp
    omega
  have room := card_le_univ (H ∪ L)
  rw [card_union_of_disjoint dis,Fintype.card_fin] at room
  have up := sum_le_sum (s := H) (fun p _ => degree_le_six lin p)
  have down := sum_le_sum (s := H) (fun p hp => (h p).mp hp)
  rw [sum_const,smul_eq_mul] at up down
  apply noMass16 (count Q 3) H.card L.card R.card (∑ p ∈ H, degree Q p)
  · rcases t with tt|tt
    · exact Or.inl ⟨tt,congrArg card (show L = R by simp [L,R,m,tt])⟩
    exact Or.inr tt
  · exact room
  · exact card_le_card sub
  · omega
  · omega
  · exact local5
  · exact local6
  · omega
  · omega

theorem peakSixteen (lin : Linear Q) (t : count Q 3 = 16) (peak : ∃ x, 5 ≤ degree Q x) :
    ∃ T a b c, Centre60 Q T a b c ∧ 5 ≤ degree Q a :=
  peakBoth16 lin (Or.inr t) peak

theorem peakFifteen (lin : Linear Q) (t : count Q 3 = 15) (peak : ∃ x, 5 ≤ degree Q x) :
    ∃ T a b c, Centre60 Q T a b c ∧ 5 ≤ degree Q a :=
  peakBoth16 lin (Or.inl t) peak

end EFL13M33Three.Outside
