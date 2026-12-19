module
public import EFL13.M20.Telling
public import EFL13.F3Colour
public import EFL13.PairCompletion
public import Mathlib.Tactic.IntervalCases
@[expose] public section

namespace EFLShortQuadNine
open Finset EFL13Geometry EFLF3

def quads (Q : Family) : Family := Q.filter (·.card = 4)
def star (F : Family) (x : Fin 13) : Family := F.filter (x ∈ ·)
def degree (Q : Family) (x : Fin 13) : ℕ := (star (quads Q) x).card
def kinds (Q : Family) : Prop := ∀ L ∈ Q, L.card = 2 ∨ L.card = 4

theorem point_tally {Q : Family} (rk : kinds Q) (lin : Linear Q) (cover : Covers Q)
    (x : Fin 13) : (star Q x).card + 2 * degree Q x = 12 := by
  have size : ∀ L ∈ Q, 2 ≤ L.card := fun L h => (rk L h).elim (fun e => by omega) (fun e => by omega)
  have w := EFLLeeg15.graadL ⟨size,lin,cover⟩ x
  change ∑ L ∈ star Q x, (L.card - 1) = 12 at w
  have value (L : Line) (hL : L ∈ star Q x) : L.card - 1 = 1 + (if L.card = 4 then 2 else 0) := by
    rcases rk L (mem_filter.mp hL).1 with h | h <;> simp [h]
  rw [sum_congr rfl value,sum_add_distrib,← sum_filter,sum_const,sum_const] at w
  have filters : (star Q x).filter (·.card = 4) = star (quads Q) x := by
    ext L
    simp [star,quads,filter_filter,and_comm]
  simpa [filters,degree,nsmul_eq_mul,mul_comm 2] using w

theorem degree_le_four {Q : Family} (rk : kinds Q) (lin : Linear Q) (cover : Covers Q)
    (x : Fin 13) : degree Q x ≤ 4 := by
  have w := point_tally rk lin cover x
  have sub : star (quads Q) x ⊆ star Q x :=
    fun L h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have b : degree Q x ≤ (star Q x).card := card_le_card sub
  omega

theorem double_count (A : Family) (f : Fin 13 → ℕ) :
    (∑ x : Fin 13, (star A x).card * f x) = ∑ L ∈ A, ∑ x ∈ L, f x := by
  have eq (x : Fin 13) : (star A x).card * f x = ∑ L ∈ star A x, f x := by
    rw [sum_const,nsmul_eq_mul]
    rfl
  rw [sum_congr rfl (fun x _ => eq x)]
  simp only [star,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun L _ => ?_)
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

theorem total_degree {Q : Family} (nq : count Q 4 = 9) :
    ∑ x : Fin 13, degree Q x = 36 := by
  have eq := double_count (quads Q) (fun _ => 1)
  have rhs : (∑ L ∈ quads Q, ∑ x ∈ L, 1) = 36 := by
    have e : ∑ L ∈ quads Q, ∑ x ∈ L, 1 = ∑ _L ∈ quads Q, 4 :=
      sum_congr rfl fun L hL => by simpa using (mem_filter.mp hL).2
    rw [e,sum_const,nsmul_eq_mul,Nat.cast_id]
    change count Q 4 * 4 = 36
    omega
  rw [rhs] at eq
  simpa [degree] using eq

theorem local_intersections {Q : Family} (lin : Linear Q) (nq : count Q 4 = 9)
    {L : Line} (hl : L ∈ quads Q) : ∑ x ∈ L, (degree Q x - 1) ≤ 8 := by
  let A := quads Q
  have one (x : Fin 13) (hx : x ∈ L) :
      degree Q x - 1 = (star (A.erase L) x).card := by
    have e : (star A x).erase L = star (A.erase L) x := by
      ext M
      simp [star,and_assoc]
    have lm : L ∈ star A x := mem_filter.mpr ⟨hl,hx⟩
    rw [← e,card_erase_of_mem lm]
    rfl
  rw [sum_congr rfl one]
  have swap : (∑ x ∈ L, (star (A.erase L) x).card) = ∑ M ∈ A.erase L, (L ∩ M).card := by
    simp only [star,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun M _ => ?_
    rw [← sum_filter,filter_mem_eq_inter]
  rw [swap]
  have bd : ∑ M ∈ A.erase L, (L ∩ M).card ≤ ∑ _M ∈ A.erase L, 1 :=
    sum_le_sum fun M hM => lin L (mem_filter.mp hl).1 M
      (mem_filter.mp (mem_of_mem_erase hM)).1 (ne_of_mem_erase hM).symm
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_erase_of_mem hl] at bd
  change _ ≤ count Q 4 - 1 at bd
  omega

theorem local_total {Q : Family} :
    (∑ L ∈ quads Q, ∑ x ∈ L, (degree Q x - 1)) =
      ∑ x : Fin 13, degree Q x * (degree Q x - 1) := (double_count _ _).symm

def histogram (Q : Family) (j : ℕ) : ℕ :=
  (univ.filter (fun x => degree Q x = j)).card

private theorem by_degree {Q : Family} (bd : ∀ x, degree Q x ≤ 4) (f : ℕ → ℕ) :
    ∑ x : Fin 13, f (degree Q x) =
      histogram Q 0 * f 0 + histogram Q 1 * f 1 + histogram Q 2 * f 2 +
      histogram Q 3 * f 3 + histogram Q 4 * f 4 := by
  have each (x : Fin 13) (_ : x ∈ univ) :
      f (degree Q x) = (if degree Q x = 0 then f 0 else 0) +
        (if degree Q x = 1 then f 1 else 0) + (if degree Q x = 2 then f 2 else 0) +
        (if degree Q x = 3 then f 3 else 0) + (if degree Q x = 4 then f 4 else 0) := by
    have := bd x
    interval_cases degree Q x <;> simp
  rw [sum_congr rfl each,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← sum_filter,← sum_filter,← sum_filter,← sum_filter,← sum_filter]
  simp [histogram]

private theorem counts {Q : Family} (bd : ∀ x, degree Q x ≤ 4) (nq : count Q 4 = 9) :
    histogram Q 0 + histogram Q 1 + histogram Q 2 + histogram Q 3 + histogram Q 4 = 13 ∧
    histogram Q 1 + 2 * histogram Q 2 + 3 * histogram Q 3 + 4 * histogram Q 4 = 36 ∧
    (∑ L ∈ quads Q, ∑ x ∈ L, (degree Q x - 1)) =
      2 * histogram Q 2 + 6 * histogram Q 3 + 12 * histogram Q 4 := by
  constructor
  · have eq := by_degree bd (fun _ => 1)
    simpa using eq.symm
  constructor
  · have eq := by_degree bd id
    have dg := total_degree nq
    simp only [id] at eq
    omega
  · have eq := by_degree bd (fun k => k * (k-1))
    rw [local_total]
    omega

private theorem no_two_low_ones {Q : Family} (lin : Linear Q) (nq : count Q 4 = 9)
    (bd : ∀ x, degree Q x ≤ 4) :
    histogram Q 1 ≠ 2 := by
  intro two
  obtain ⟨size,inc,moment⟩ := counts bd nq
  have bound : ∑ L ∈ quads Q, ∑ x ∈ L, (degree Q x-1) ≤ 72 := by
    have h := sum_le_sum (s := quads Q) (fun L hL => local_intersections lin nq hL)
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at h
    change _ ≤ count Q 4 * 8 at h
    omega
  have h4 : histogram Q 4 = 1 := by omega
  have full : ∑ L ∈ quads Q, ∑ x ∈ L, (degree Q x-1) = 72 := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < histogram Q 1)
  have x1 := (mem_filter.mp hx).2
  have pos : 0 < (star (quads Q) x).card := by change 0 < degree Q x; omega
  obtain ⟨L,hL⟩ := card_pos.mp pos
  obtain ⟨Lq,Lx⟩ := mem_filter.mp hL
  have c4 := (mem_filter.mp Lq).2
  have boundL : ∑ y ∈ L, (degree Q y - 1) ≤ 7 := by
    have e (y : Fin 13) (_ : y ∈ L.erase x) :
        degree Q y - 1 ≤ 2 + (if degree Q y = 4 then 1 else 0) := by
      have := bd y
      split <;> omega
    have z := sum_le_sum e
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      Nat.cast_id,Nat.cast_id,mul_one,card_erase_of_mem Lx,c4] at z
    have sub : (L.erase x).filter (fun y => degree Q y = 4) ⊆ univ.filter (fun y => degree Q y = 4) :=
      filter_subset_filter _ (subset_univ _)
    have upper := card_le_card sub
    change _ ≤ histogram Q 4 at upper
    rw [← sum_erase_add _ _ Lx,x1]
    omega
  have elsewhere := sum_le_sum (s := (quads Q).erase L)
    (fun M hm => local_intersections lin nq (mem_of_mem_erase hm))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem Lq] at elsewhere
  change _ ≤ (count Q 4 - 1) * 8 at elsewhere
  rw [← sum_erase_add _ _ Lq] at full
  omega

def low (Q : Family) : Line := univ.filter (fun x => degree Q x ≤ 1)
def atMostTwo (Q : Family) : Line := univ.filter (fun x => degree Q x ≤ 2)

theorem low_bounds {Q : Family} (rk : kinds Q) (lin : Linear Q) (cover : Covers Q)
    (nq : count Q 4 = 9) : (low Q).card ≤ 1 ∧ (atMostTwo Q).card ≤ 6 := by
  have bd := degree_le_four rk lin cover
  obtain ⟨size,inc,moment⟩ := counts bd nq
  have no := no_two_low_ones lin nq bd
  have bound : ∑ L ∈ quads Q, ∑ x ∈ L, (degree Q x-1) ≤ 72 := by
    have h := sum_le_sum (s := quads Q) (fun L hL => local_intersections lin nq hL)
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at h
    change _ ≤ count Q 4 * 8 at h
    omega
  have c1 : (low Q).card = histogram Q 0 + histogram Q 1 := by
    have eq := by_degree bd (fun k => if k ≤ 1 then 1 else 0)
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id] at eq
    simpa [low] using eq
  have c2 : (atMostTwo Q).card = histogram Q 0 + histogram Q 1 + histogram Q 2 := by
    have eq := by_degree bd (fun k => if k ≤ 2 then 1 else 0)
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id] at eq
    simpa [atMostTwo] using eq
  omega

end EFLShortQuadNine
