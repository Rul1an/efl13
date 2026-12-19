module
public import EFL13.M33Three.CoreRepaint
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q S : Family} {h k x y : Fin 13}

theorem exact_degrees (lin : Linear Q) (t : count Q 3 = 13)
    (lo : 121 ≤ energy Q) (hi : energy Q ≤ 122) :
    ∃ x y h k, x ≠ y ∧ h ≠ k ∧ degree Q x = 2 ∧ degree Q y = 2 ∧ degree Q h = 4 ∧
      degree Q k = 4 ∧ (∀ p, degree Q p = 4 ↔ p = h ∨ p = k) ∧ energy Q = 121 := by
  let g (p) := degree Q p * degree Q p + 12 - 7 * degree Q p
  let f (p) := degree Q p * degree Q p + 6 - 5 * degree Q p
  have total : ∑ p : Fin 13, degree Q p = 39 := by
    rw [incidence]
    simp only [univ_inter]
    have three (T : Line) (ht : T ∈ tri Q) : T.card = 3 := (mem_filter.mp ht).2
    change (tri Q).card = 13 at t
    rw [sum_congr rfl three,sum_const,smul_eq_mul,t]
  have calc1 : ∀ i : Fin 7, (i.val*i.val+12-7*i.val) + 7*i.val = i.val*i.val+12 ∧
      (i.val*i.val+6-5*i.val) + 5*i.val = i.val*i.val+6 := by decide +kernel
  have eq (p : Fin 13) := calc1 ⟨degree Q p,Nat.lt_succ_of_le (degree_le_six lin p)⟩
  have eg : ∑ p, (g p + 7 * degree Q p) = ∑ p, (degree Q p * degree Q p + 12) :=
    sum_congr rfl (fun p _ => (eq p).1)
  have ef : ∑ p, (f p + 5 * degree Q p) = ∑ p, (degree Q p * degree Q p + 6) :=
    sum_congr rfl (fun p _ => (eq p).2)
  simp only [sum_add_distrib,← mul_sum,total,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at eg ef
  unfold energy at lo hi
  have small (p) : g p ≤ 5 ∧ f p ≤ 5 := by
    have := single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) (mem_univ p)
    have := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ p)
    omega
  have calc2 : ∀ i : Fin 7, (i.val*i.val+12-7*i.val) ≤ 5 → (i.val*i.val+6-5*i.val) ≤ 5 →
      2 ≤ i.val ∧ i.val ≤ 4 ∧
      (i.val*i.val+12-7*i.val) = 2 * (if i.val = 2 then 1 else 0) ∧
      (i.val*i.val+6-5*i.val) = 2 * (if i.val = 4 then 1 else 0) := by decide +kernel
  have value (p) := calc2 ⟨degree Q p,Nat.lt_succ_of_le (degree_le_six lin p)⟩ (small p).1 (small p).2
  have l : ∑ p, g p = 2 * (univ.filter fun p => degree Q p = 2).card := by
    rw [card_filter,mul_sum]
    exact sum_congr rfl fun p _ => (value p).2.2.1
  have u : ∑ p, f p = 2 * (univ.filter fun p => degree Q p = 4).card := by
    rw [card_filter,mul_sum]
    exact sum_congr rfl fun p _ => (value p).2.2.2
  obtain ⟨x,y,ne,low⟩ := card_eq_two.mp
    (show (univ.filter fun p => degree Q p = 2).card = 2 by omega)
  obtain ⟨h,k,ne2,high⟩ := card_eq_two.mp
    (show (univ.filter fun p => degree Q p = 4).card = 2 by omega)
  have lx (p) : degree Q p = 2 ↔ p = x ∨ p = y := by
    have := Finset.ext_iff.mp low p
    simpa using this
  have hx (p) : degree Q p = 4 ↔ p = h ∨ p = k := by
    have := Finset.ext_iff.mp high p
    simpa using this

  have size := congrArg Finset.card low
  rw [card_insert_of_notMem (by simpa using ne),card_singleton] at size
  refine ⟨x,y,h,k,ne,ne2,(lx _).mpr (.inl rfl),(lx _).mpr (.inr rfl),
    (hx _).mpr (.inl rfl),(hx _).mpr (.inr rfl),hx,?_⟩
  unfold energy
  omega


theorem arm_adj {A B : Line} (sb : B ∈ S) (ne : A ≠ B) {p : Fin 13}
    (a : p ∈ A) (b : p ∈ B) : B ∈ touch S A :=
  mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm,sb⟩,⟨p,mem_inter.mpr ⟨a,b⟩⟩⟩

theorem lone_inter (lin : Linear Q) {A B : Line} (sa : A ∈ tri Q) (sb : B ∈ tri Q)
    (ne : A ≠ B) {p z : Fin 13} (ap : p ∈ A) (bp : p ∈ B) (az : z ∈ A) (bz : z ∈ B) : z = p :=
  card_le_one.mp (lin A (mem_filter.mp sa).1 B (mem_filter.mp sb).1 ne)
    z (mem_inter.mpr ⟨az,bz⟩) p (mem_inter.mpr ⟨ap,bp⟩)

def LowLine (S : Family) (T : Line) := T ∈ S ∧ (touch S T).card = 6

set_option maxHeartbeats 450000 in
theorem arms (lin : Linear Q) (t : count Q 3 = 13) (hi : energy Q ≤ 122) (crit : Critical (tri Q))
    (dx : degree Q x = 2) (hk : h ≠ k) (dh : degree Q h = 4) (dk : degree Q k = 4)
    (high : ∀ p, degree Q p = 4 ↔ p = h ∨ p = k) :
    ∃ A B, LowLine (tri Q) A ∧ LowLine (tri Q) B ∧ x ∈ A ∧ x ∈ B ∧ h ∈ A ∧ k ∈ B ∧
      k ∉ A ∧ h ∉ B ∧ (∀ p ∈ A, p ≠ x → 3 ≤ degree Q p) ∧
      (∀ p ∈ B, p ≠ x → 3 ≤ degree Q p) := by
  obtain ⟨T,U,ne,eq⟩ := card_eq_two.mp (show ((tri Q).filter (x ∈ ·)).card = 2 from dx)
  have st : T ∈ (tri Q).filter (x ∈ ·) := eq.symm ▸ mem_insert_self _ _
  have su : U ∈ (tri Q).filter (x ∈ ·) := eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨tt,xt⟩ := mem_filter.mp st
  obtain ⟨tu,xu⟩ := mem_filter.mp su
  have hx : h ≠ x := fun e => by rw [e,dx] at dh; contradiction
  have kx : k ≠ x := fun e => by rw [e,dx] at dk; contradiction
  have score (L) (tl : L ∈ tri Q) (xl : x ∈ L) :
      (touch (tri Q) L).card + 3 = 2 + ∑ p ∈ L.erase x, degree Q p := by
    have e := touch_score lin (Subset.rfl : tri Q ⊆ tri Q) tl
    have idg (p) : degree (tri Q) p = degree Q p := by
      unfold degree
      rw [tri_sub (Subset.rfl : tri Q ⊆ tri Q)]
    simp_rw [idg] at e
    rwa [← add_sum_erase _ _ xl,dx] at e
  have need (L) (tl : L ∈ tri Q) (xl : x ∈ L) : h ∈ L ∨ k ∈ L := by
    by_contra! no
    have up := sum_le_sum (s:=L.erase x) (fun p hp => show degree Q p ≤ 3 from by
      have neq : degree Q p ≠ 4 := fun e => by
        rcases (high p).mp e with rfl|rfl
        · exact no.1 (mem_erase.mp hp).2
        · exact no.2 (mem_erase.mp hp).2
      have := (tight_range lin t hi p).2
      omega)
    rw [sum_const,smul_eq_mul,card_erase_of_mem xl,(mem_filter.mp tl).2] at up
    have := score L tl xl
    have := crit.large L tl
    omega
  have a : ¬ (h ∈ T ∧ h ∈ U) := fun j => hx (lone_inter lin tt tu ne xt xu j.1 j.2)
  have b : ¬ (k ∈ T ∧ k ∈ U) := fun j => kx (lone_inter lin tt tu ne xt xu j.1 j.2)
  have exactly (L) (tl : L ∈ tri Q) (xl : x ∈ L) (one : ¬ (h ∈ L ∧ k ∈ L)) :
      LowLine (tri Q) L ∧ ∀ p ∈ L, p ≠ x → 3 ≤ degree Q p := by
    have e := score L tl xl
    have big := crit.large L tl
    have step (p) (hp : p ∈ L.erase x) :
        3 ≤ degree Q p ∧ (touch (tri Q) L).card = 6 := by
      obtain ⟨q,hq⟩ := card_eq_one.mp (show ((L.erase x).erase p).card = 1 by
        rw [card_erase_of_mem hp,card_erase_of_mem xl,(mem_filter.mp tl).2])
      have ql : q ∈ (L.erase x).erase p := hq.symm ▸ mem_singleton_self _
      obtain ⟨qp,ql⟩ := mem_erase.mp ql
      have different : ¬ (degree Q p = 4 ∧ degree Q q = 4) := by
        rw [high,high]
        have := (mem_erase.mp hp).2
        have := (mem_erase.mp ql).2
        grind
      have := (tight_range lin t hi p).2
      have := (tight_range lin t hi q).2
      rw [← add_sum_erase _ _ hp,hq,sum_singleton] at e
      omega
    obtain ⟨p,pl⟩ := card_pos.mp (show 0 < (L.erase x).card by rw [card_erase_of_mem xl,(mem_filter.mp tl).2]; decide)
    exact ⟨⟨tl,(step p pl).2⟩,fun r h n => (step r (mem_erase.mpr ⟨n,h⟩)).1⟩
  have th := need T tt xt
  have uh := need U tu xu
  obtain ⟨lt,at'⟩ := exactly T tt xt (fun z => uh.elim (fun u => a ⟨z.1,u⟩) (fun u => b ⟨z.2,u⟩))
  obtain ⟨lu,au⟩ := exactly U tu xu (fun z => th.elim (fun v => a ⟨v,z.1⟩) (fun v => b ⟨v,z.2⟩))
  rcases th with ht|kt
  · have u := uh.resolve_left (fun u => a ⟨ht,u⟩)
    exact ⟨T,U,lt,lu,xt,xu,ht,u,fun v => b ⟨v,u⟩,fun v => a ⟨ht,v⟩,at',au⟩
  have u := uh.resolve_right (fun v => b ⟨kt,v⟩)
  exact ⟨U,T,lu,lt,xu,xt,u,kt,fun v => b ⟨kt,v⟩,fun v => a ⟨v,u⟩,au,at'⟩

end EFL13M33Three.Outside.Regular
