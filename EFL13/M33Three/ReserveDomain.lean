module
public import EFL13.M33Three.ReserveLimit
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}

abbrev Distribution := ℕ × ℕ × ℕ × ℕ × ℕ

def eight : List Distribution :=
  [(1,0,0,9,3),(0,2,0,7,4),(0,1,3,4,5),(0,1,2,6,4),(0,1,1,8,3),
   (0,0,6,1,6),(0,0,5,3,5),(0,0,4,5,4)]

def hist (Q : Family) : Distribution :=
  ((low Q 0).card,(low Q 1).card,(low Q 2).card,(low Q 3).card,(low Q 4).card)

theorem table {a b c d e n : ℕ} (size : a + b + c + d + e = 13)
    (sum : b + c*2 + d*3 + e*4 = 39) (sq : b + c*4 + d*9 + e*16 = n)
    (lo : 125 ≤ n) (hi : n ≤ 130) : (a,b,c,d,e) ∈ eight := by
  have r : 4 ≤ 6*a + 3*b + c ∧ 6*a + 3*b + c ≤ 6 := by omega
  have v : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 2 ∧ c = 0) ∨
      (a = 0 ∧ b = 1 ∧ (c = 3 ∨ c = 2 ∨ c = 1)) ∨
      (a = 0 ∧ b = 0 ∧ (c = 6 ∨ c = 5 ∨ c = 4)) := by omega
  rcases v with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl|rfl|rfl⟩|⟨rfl,rfl,rfl|rfl|rfl⟩ <;>
    simp [eight] <;> omega

theorem flat_list (lin : Linear Q) (t : count Q 3 = 13) (lo : 125 ≤ energy Q) (flat : Flat Q) :
    hist Q ∈ eight := by
  obtain ⟨sz,s,e⟩ := distribution (flat_top lin t flat) t
  exact table sz s e lo (flat_energy t flat)

def Steep (Q : Family) :=
  ∃ T ∈ tri Q, (EFL13M33Three.Outside.away Q T).card ≤ 4 ∧
    ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ 4 ≤ degree Q p ∧ 3 ≤ degree Q q

theorem steep (lin : Linear Q) (t : count Q 3 = 13) (no : ¬ Flat Q) : Steep Q := by
  unfold Flat at no
  push Not at no
  obtain ⟨T,ht,large⟩ := no
  have far := hits_exact lin ht
  obtain ⟨p,pt,dp⟩ : ∃ p ∈ T, 4 ≤ degree Q p := by
    by_contra! h
    have le := sum_le_sum (s:=T) (fun p pt => Nat.le_of_lt_succ (h p pt))
    rw [sum_const,smul_eq_mul,(mem_filter.mp ht).2] at le
    omega
  refine ⟨T,ht,by omega,p,pt,?_⟩
  by_contra! no
  have small (q) (hq : q ∈ T.erase p) : degree Q q ≤ 2 :=
    Nat.le_of_lt_succ (no q (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm dp)
  have le := sum_le_sum small
  rw [sum_const,smul_eq_mul,card_erase_of_mem pt,(mem_filter.mp ht).2] at le
  rw [← add_sum_erase _ _ pt] at large
  have := degree_le_six lin p
  omega

def Domain (Q : Family) : Prop :=
  125 ≤ energy Q ∧ (Steep Q ∨
    (Pivot Q ∧ Flat Q ∧ (∀ p, degree Q p ≤ 4) ∧ hist Q ∈ eight))

theorem necessary (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (no : ¬ Colorable Q) : Domain Q := by
  by_contra fail
  apply no
  apply reduce125 lin sz cov cap t
  intro piv e
  apply False.elim
  apply fail
  refine ⟨e,?_⟩
  by_cases f : Flat Q
  · exact .inr ⟨piv,f,flat_top lin t f,flat_list lin t e f⟩
  exact .inl (steep lin t f)
end EFL13M33Three.Outside.Regular.Reserve
