module
public import EFL13.M33Three.SingleEnergy
@[expose] public section
namespace EFL13M33Three.Outside.Regular.TripleLow
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S : Family} {x y z : Fin 13} {c : Line → Fin 6}

theorem distinct {a b d : Finset (Fin 6)} (ra : 2 ≤ a.card) (rb : 2 ≤ b.card)
    (rd : 2 ≤ d.card) (spread : 3 ≤ (a ∪ b ∪ d).card) :
    ∃ i ∈ a, ∃ j ∈ b, ∃ k ∈ d, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have other (s : Finset (Fin 6)) (h : 2 ≤ s.card) (i : Fin 6) : ∃ j ∈ s, j ≠ i := by
    obtain ⟨j,hj,out⟩ := exists_mem_notMem_of_card_lt_card
      (show ({i} : Finset (Fin 6)).card < s.card by rw [card_singleton]; omega)
    exact ⟨j,hj,fun e => out (mem_singleton.mpr e)⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < a.card by omega)
  obtain ⟨j,hj,ji⟩ := other b rb i
  obtain ⟨k,hk,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset (Fin 6)).card < (a ∪ b ∪ d).card by
      have := card_insert_le i ({j} : Finset (Fin 6))
      rw [card_singleton] at this
      omega)
  simp only [mem_insert,mem_singleton,not_or] at out
  by_cases kd : k ∈ d
  · exact ⟨i,hi,j,hj,k,kd,ji.symm,Ne.symm out.1,Ne.symm out.2⟩
  rcases mem_union.mp ((mem_union.mp hk).resolve_right kd) with ka|kb
  · obtain ⟨l,hl,lj⟩ := other d rd j
    exact ⟨k,ka,j,hj,l,hl,out.2,fun e => kd (e.symm ▸ hl),lj.symm⟩
  obtain ⟨l,hl,li⟩ := other d rd i
  exact ⟨i,hi,k,kb,l,hl,Ne.symm out.1,li.symm,fun e => kd (e.symm ▸ hl)⟩

theorem union_three (a b d : Finset (Fin 6)) (ra : a.card ≤ 2) (rb : b.card ≤ 2)
    (rd : d.card ≤ 2) : 3 ≤ ((a ∪ b)ᶜ ∪ (b ∪ d)ᶜ ∪ (d ∪ a)ᶜ).card := by
  let W := (a ∪ b)ᶜ ∪ (b ∪ d)ᶜ ∪ (d ∪ a)ᶜ
  have count (i : Fin 6) (_ : i ∈ univ) :
      2 ≤ (if i ∈ a then 1 else 0) + (if i ∈ b then 1 else 0) +
        (if i ∈ d then 1 else 0) + 2 * (if i ∈ W then 1 else 0) := by
    simp only [W,mem_union,mem_compl]
    by_cases ia : i ∈ a <;> by_cases ib : i ∈ b <;> by_cases id : i ∈ d <;> simp [ia,ib,id]
  have n := sum_le_sum count
  simp only [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,univ_inter,sum_const,
    smul_eq_mul,card_univ,Fintype.card_fin] at n
  change 3 ≤ W.card
  omega

theorem triangle (ok : Paint (tri Q) c) (dx : degree Q x = 2)
    (dy : degree Q y = 2) (dz : degree Q z = 2) :
    Six (insert {z,x} (insert {y,z} (insert {x,y} (tri Q)))) := by
  let F (p) := EFLFan.used (tri Q) c p
  have small (p) (hp : degree Q p = 2) : (F p).card ≤ 2 := card_image_le.trans hp.le
  have rich (p q) (hp : degree Q p = 2) (hq : degree Q q = 2) :
      2 ≤ (choices Q p c q).card := by
    have := small p hp
    have := small q hq
    have := card_union_le (F p) (F q)
    change 2 ≤ ((F p ∪ F q)ᶜ).card
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨i,ia,j,jb,k,kd,ij,ik,jk⟩ :=
    distinct (rich x y dx dy) (rich y z dy dz) (rich z x dz dx)
      (union_three (F x) (F y) (F z) (small x dx) (small y dy) (small z dz))
  exact three ok (available ia) (available jb) (available kd) ij ik jk
end EFL13M33Three.Outside.Regular.TripleLow
