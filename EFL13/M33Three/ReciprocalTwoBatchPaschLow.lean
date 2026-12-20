module
public import EFL13.M33Three.ReciprocalTwoBatchZeroEnd
public import EFL13.M33Three.ReciprocalTwoBatchPaschSize
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000

set_option synthInstance.maxSize 4096 in
private theorem wideSix : ∀ j k : Fin 7, 4 ≤ k.val → k.val ≤ j.val →
    17 * (60 / 6 + 60 / j.val + 60 / k.val) ≤ 780 ∧
    (6,j.val,k.val,19-(6+j.val+k.val)) ∈ large17 := by decide +kernel

theorem sixLow44 {Q : Family} (p : WideTables17) (q : LL.Space Q)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 17) (bad : ¬ Colorable Q)
    (x : Fin 13) (dx : degree Q x = 6) :
    6 ≤ (univ.filter (fun y => degree Q y ≤ 3)).card := by
  let L : Line := univ.filter (fun y => degree Q y ≤ 3)
  have l (y) : y ∈ L ↔ degree Q y ≤ 3 := by simp [L]
  refine dx ▸ manyLow17 q.linear L l x (by omega) ?_
  intro T ht hx
  obtain ⟨a,b,c,ab,ac,bc,e,lo,hi⟩ := ordered60 ht
  by_cases small : degree Q c ≤ 3
  · exact card_pos.mpr ⟨c,mem_inter.mpr ⟨by simp [e],(l c).mpr small⟩⟩
  have cap6 := degree_le_six q.linear a
  have da : degree Q a = 6 := by
    simp only [e,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> omega
  have tally := hits_exact q.linear ht
  have sum3 (f : Fin 13 → ℕ) : (∑ y ∈ T, f y) = f a + f b + f c := by
    simp [e,ab,ac,bc,Nat.add_assoc]
  rw [sum3] at tally
  obtain ⟨weight,good⟩ := wideSix ⟨degree Q b,by omega⟩ ⟨degree Q c,by omega⟩ (by simp; omega) lo
  have cen : Centre60 Q T a b c :=
    ⟨ht,ab,ac,bc,e,⟨lo,hi⟩,by omega,cap6,by rw [t,da]; exact weight,tally⟩
  have m : (degree Q a,degree Q b,degree Q c,(Outside.away Q T).card) ∈ large17 := by
    rw [da,show (Outside.away Q T).card = 19-(6+degree Q b+degree Q c) by omega]
    exact good
  have u := wide17 p q cap cen m bad
  simp only [rest17,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at u
  rcases u with h|h|h|⟨ia,ib,ic,one⟩
  · omega
  · omega
  · omega
  exact (bad (close666 q cap cen ia ib ic one)).elim
end EFL13M33Three.QuadNine.Walk10
