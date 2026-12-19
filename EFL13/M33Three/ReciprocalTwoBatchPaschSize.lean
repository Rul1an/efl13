module
public import EFL13.M33Three.ReciprocalTwoBatchWide17
public import EFL13.M33Three.ReciprocalTwoBatchZeroSolve
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside
set_option maxHeartbeats 4800000

private theorem fourOnSix {D : Family} (lin : Linear D) (sz : ∀ M ∈ D, M.card = 3)
    (out : D.card = 4) (small : (support D).card ≤ 6) :
    (support D).card = 6 ∧ ∀ x ∈ support D, (D.filter (x ∈ ·)).card = 2 := by
  let S := support D
  have inside (M) (m : M ∈ D) : M ⊆ S := fun _ h => mem_biUnion.mpr ⟨M,m,h⟩
  have bound (x) (hx : x ∈ S) : (D.filter (x ∈ ·)).card ≤ 2 := by
    let V := D.filter (x ∈ ·)
    have size (M) (m : M ∈ V) : (M.erase x).card = 2 := by
      obtain ⟨v,u⟩ := mem_filter.mp m
      rw [card_erase_of_mem u,sz M v]
    have dis (M) (m : M ∈ V) (N) (n : N ∈ V) (ne : M ≠ N) :
        Disjoint (M.erase x) (N.erase x) :=
      punctured_disjoint lin x (mem_filter.mp m).1 (mem_filter.mp n).1
        (mem_filter.mp m).2 (mem_filter.mp n).2 ne
    have sub : V.biUnion (fun M => M.erase x) ⊆ S.erase x := by
      intro p h
      obtain ⟨M,m,l⟩ := mem_biUnion.mp h
      exact mem_erase.mpr ⟨(mem_erase.mp l).1,inside M (mem_filter.mp m).1 (mem_erase.mp l).2⟩
    have total := card_le_card sub
    rw [card_biUnion dis,sum_congr rfl size,sum_const,smul_eq_mul,card_erase_of_mem hx] at total
    change S.card ≤ 6 at small
    change V.card ≤ 2
    omega
  have total : (∑ x ∈ S, (D.filter (x ∈ ·)).card) = 12 := by
    simp only [card_filter]
    rw [sum_comm]
    have each (M) (m : M ∈ D) : (∑ x ∈ S, if x ∈ M then 1 else 0 : ℕ) = 3 := by
      rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (inside M m),sz M m]
    rw [sum_congr rfl each,sum_const,smul_eq_mul,out]
  have sum : (∑ _x ∈ S, (2 : ℕ)) = 2 * S.card := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
  change S.card ≤ 6 at small
  have le := sum_le_sum bound
  rw [total,sum] at le
  refine ⟨show S.card = 6 by omega,?_⟩
  intro x hx
  by_contra ne
  have lt := sum_lt_sum bound ⟨x,hx,lt_of_le_of_ne (bound x hx) ne⟩
  rw [total,sum] at lt
  omega

theorem paschSize {Q : Family} {T : Line} {a b c : Fin 13}
    (q : LL.Space Q) (h : Centre60 Q T a b c)
    (da : degree Q a = 6) (db : degree Q b = 6) (dc : degree Q c = 3)
    (out : (Outside.away Q T).card = 4)
    (low : 6 ≤ (univ.filter (fun x => degree Q x ≤ 3)).card) :
    7 ≤ (support (Outside.away Q T)).card := by
  -- The two full rows suffice, independently of the third degree.
  have _ := dc
  let D := Outside.away Q T
  let S := support D
  by_contra! small
  have sub (M) (m : M ∈ D) := (mem_filter.mp (mem_filter.mp m).1).1
  have lin : Linear D := fun M m N n => q.linear M (sub M m) N (sub N n)
  have size (M) (m : M ∈ D) := (mem_filter.mp (mem_filter.mp m).1).2
  obtain ⟨six,two⟩ := fourOnSix lin size out (Nat.le_of_lt_succ small)
  have off (M) (m : M ∈ D) : Disjoint T M :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (mem_filter.mp m).2)
  have apart (p) (hp : p ∈ T) : p ∉ S := by
    intro ps
    obtain ⟨M,m,k⟩ := mem_biUnion.mp ps
    exact disjoint_left.mp (off M m) hp k
  have ha : a ∈ T := by simp [h.shape]
  have hb : b ∈ T := by simp [h.shape]
  have full (p) (hp : p ∈ T) (deg : degree Q p = 6) :
      ∀ x ∈ S, ∃ M ∈ tri Q, p ∈ M ∧ x ∈ M := by
    obtain ⟨row,count⟩ := rowLaw60 q h.mem hp
    have eq : support (row60 Q T p) = Tᶜ := eq_of_subset_of_card_le row.subset (by
      rw [row.card,card_compl,Fintype.card_fin,(mem_filter.mp h.mem).2]
      omega)
    intro x hx
    have xs : x ∈ support (row60 Q T p) := eq.symm ▸
      (show x ∈ Tᶜ from mem_compl.mpr (fun k => apart x k hx))
    obtain ⟨e,m,k⟩ := mem_biUnion.mp xs
    obtain ⟨M,n,rfl⟩ := mem_image.mp m
    obtain ⟨t,u⟩ := mem_filter.mp (mem_erase.mp n).2
    exact ⟨M,t,u,(mem_sdiff.mp k).1⟩
  have high (x) (hx : x ∈ S) : 4 ≤ degree Q x := by
    obtain ⟨M,m,am,xm⟩ := full a ha da x hx
    obtain ⟨N,n,bn,xn⟩ := full b hb db x hx
    have ne : M ≠ N := by
      intro eq
      have mt := q.eq (mem_filter.mp m).1 (mem_filter.mp h.mem).1 h.ab am (eq.symm ▸ bn) ha hb
      exact apart x (mt ▸ xm) hx
    let V := D.filter (x ∈ ·)
    have nm : M ∉ V := fun i => disjoint_left.mp (off M (mem_filter.mp i).1) ha am
    have nn : N ∉ V := fun i => disjoint_left.mp (off N (mem_filter.mp i).1) hb bn
    have subV : V ⊆ (tri Q).filter (x ∈ ·) := by
      intro L l
      obtain ⟨v,w⟩ := mem_filter.mp l
      exact mem_filter.mpr ⟨(mem_filter.mp v).1,w⟩
    have le := card_le_card (insert_subset (mem_filter.mpr ⟨m,xm⟩)
      (insert_subset (mem_filter.mpr ⟨n,xn⟩) subV))
    have vn : M ∉ insert N V := by simp [ne,nm]
    have len : V.card = 2 := two x hx
    rw [card_insert_of_notMem vn,card_insert_of_notMem nn,len] at le
    exact le
  let L : Line := univ.filter (fun x => degree Q x ≤ 3)
  have large : insert a (insert b S) ⊆ Lᶜ := by
    intro x m
    apply mem_compl.mpr
    intro xl
    have sm := (mem_filter.mp xl).2
    simp only [mem_insert] at m
    rcases m with rfl|rfl|u
    · omega
    · omega
    have := high x u
    omega
  have le := card_le_card large
  have na : a ∉ insert b S := by simp [h.ab,apart a ha]
  have len : S.card = 6 := six
  rw [card_insert_of_notMem na,card_insert_of_notMem (apart b hb),len,
    card_compl,Fintype.card_fin] at le
  change 6 ≤ L.card at low
  omega

end EFL13M33Three.QuadNine.Walk10
