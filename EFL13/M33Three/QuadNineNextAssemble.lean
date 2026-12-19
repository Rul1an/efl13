module
public import EFL13.M33Three.QuadNineNextRestore
public import EFL13.M33Three.QuadNineColdJoin
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family)
open EFLOuter (mask img digit emb img_mask mask_injective sortL)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
namespace Next

open EFL13M33Three.Vacancy (deg)
theorem select (R : Fin 4 → Family) {cap : ℕ} (limit : cap ≤ 2)
    (bound : (univ.filter (fun i => (0 : Point) ∈ support (R i))).card ≤ cap) :
    ∃ i j k : Fin 4, (0 : Point) ∉ support (R i) ∧ (1 < cap ∨ (0 : Point) ∉ support (R j)) ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ i ≠ 3 ∧ j ≠ 3 ∧ k ≠ 3 ∧
      (∀ a, a = i ∨ a = j ∨ a = k ∨ a = 3) := by
  by_cases small : cap ≤ 1
  · obtain ⟨i,j,k,a,b,t⟩ := Two.order R (bound.trans small)
    exact ⟨i,j,k,a,.inr b,t⟩
  have large : 1 < cap := by omega
  by_cases a : (0 : Point) ∈ support (R 0)
  · by_cases b : (0 : Point) ∈ support (R 1)
    · have c : (0 : Point) ∉ support (R 2) := by
        intro use2
        have sub : ({0,1,2} : Finset (Fin 4)) ⊆
            univ.filter (fun i => (0 : Point) ∈ support (R i)) := by
          intro i m
          simp only [mem_insert,mem_singleton] at m
          rcases m with rfl|rfl|rfl <;> exact mem_filter.mpr ⟨mem_univ _,by assumption⟩
        exact (by decide : ¬({0,1,2} : Finset (Fin 4)).card ≤ 2)
          ((card_le_card sub).trans (bound.trans limit))
      exact ⟨2,0,1,c,.inl large,by decide +kernel⟩
    exact ⟨1,0,2,b,.inl large,by decide +kernel⟩
  exact ⟨0,1,2,a,.inl large,by decide +kernel⟩

def Supply (H : Family) :=
  ∀ R : Fin 4 → Family, (∀ i, Valid H (R i) (if i=3 then 3 else 4)) →
    (∀ i j, i ≠ j → Disjoint (R i) (R j)) →
    (univ.filter (fun i => (0 : Point) ∈ support (R i))).card < deg H 0 →
    ∃ c : Line → Shade, Works firstNine H c ∧ ∀ i, Fits c 8 (R i)

theorem assemble {H : Family} {es : List ℕ} {W : Board} {pairs : PairList} {cap : ℕ}
    (ls : Listed H es) (tr : ∀ M ∈ H, M.card = 3)
    (ok : check es W = true) (norm : Routes H cap pairs)
    (boards : ∀ q ∈ pairs, square W (tickets es W) (pool es W) cap q = true)
    (deg0 : deg H 0 = cap+1) (limit : cap ≤ 2) : Supply H := by
  intro R g dis hot
  rw [deg0] at hot
  have bound := Nat.le_of_lt_succ hot
  obtain ⟨i,j,k,a,b,ij,ik,jk,iu,ju,ku,all⟩ := select R limit bound
  have bu : cost (R j) + cost (R k) + cost (R 3) ≤ cap := by
    have mass : (∑ x, cost (R x)) ≤ cap := by
      simp only [cost,← sum_filter,sum_const,smul_eq_mul,mul_one]
      exact bound
    have eq : (univ : Finset (Fin 4)) = {i,j,k,3} := by
      ext t
      simp only [mem_univ,mem_insert,mem_singleton,true_iff]
      exact all t
    rw [eq,sum_insert (by simp [ij,ik,iu]),sum_insert (by simp [jk,ju]),
      sum_insert (by simp [ku]),sum_singleton] at mass
    omega
  have big (x : Fin 4) (d : x ≠ 3) : Valid H (R x) 4 := by simpa only [ite_eq_right d] using g x
  have small : Valid H (R 3) 3 := by simpa using g 3
  obtain ⟨c,p,va,vb,vc,vd⟩ := restore ls tr ok norm boards (big i iu) (big j ju) (big k ku) small a b
    (dis _ _ ij) (dis _ _ ik) (dis _ _ iu) (dis _ _ jk) (dis _ _ ju) (dis _ _ ku) bu
  refine ⟨c,p,?_⟩
  intro l
  rcases all l with rfl|rfl|rfl|rfl
  · exact va
  · exact vb
  · exact vc
  · exact vd
end Next
end EFL13M33Three.QuadNine.Stripe3.Two
