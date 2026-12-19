module
public import EFL13.M33Three.OutsideIncidence
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset

/-- Two points in one triple both have degree strictly larger than k. -/
def Linked (Q : Family) (k : ℕ) : Prop :=
  ∃ T ∈ tri Q, ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ k < degree Q p ∧ k < degree Q q

private theorem mate_bound {Q : Family} (lin : Linear Q) (H : Line) (p : Fin 13)
    (mates : ∀ T ∈ tri Q, p ∈ T → T.erase p ⊆ Hᶜ) : 2 * degree Q p ≤ Hᶜ.card := by
  let S := (tri Q).filter (p ∈ ·)
  have size (T) (ht : T ∈ S) : (T.erase p).card = 2 := by
    obtain ⟨h,m⟩ := mem_filter.mp ht
    rw [card_erase_of_mem m,(mem_filter.mp h).2]
  have dis (T) (h : T ∈ S) (L) (j : L ∈ S) (ne : T ≠ L) : Disjoint (T.erase p) (L.erase p) :=
    EFL13M33Three.punctured_disjoint lin p (mem_filter.mp (mem_filter.mp h).1).1
      (mem_filter.mp (mem_filter.mp j).1).1 (mem_filter.mp h).2 (mem_filter.mp j).2 ne
  have sub : S.biUnion (fun T => T.erase p) ⊆ Hᶜ := by
    intro x hx
    obtain ⟨T,ht,xt⟩ := mem_biUnion.mp hx
    exact mates T (mem_filter.mp ht).1 (mem_filter.mp ht).2 xt
  have bound := card_le_card sub
  rw [card_biUnion dis, sum_congr rfl size, sum_const, smul_eq_mul] at bound
  simpa only [degree,S,Nat.mul_comm] using bound

def highPoints (Q : Family) (k : ℕ) : Line := univ.filter (fun x => k < degree Q x)

/-- Incidence bounds on the actual set of high points, retaining the equality data. -/
theorem high_point_bounds {Q : Family} (lin : Linear Q) (k : ℕ) (absent : ¬ Linked Q k) :
    let H := highPoints Q k
    2 * count Q 3 ≤ k * (13-H.card) ∧
    3 * count Q 3 ≤ H.card * ((13-H.card)/2) + k * (13-H.card) ∧
    (∀ p ∈ H, degree Q p ≤ (13-H.card)/2) ∧
    (∀ T ∈ tri Q, (H ∩ T).card ≤ 1) ∧
    (∑ p : Fin 13, degree Q p) = 3 * count Q 3 := by
  let H := highPoints Q k
  let t := (tri Q).card
  have hi {p} : p ∈ H ↔ k < degree Q p := by simp [H,highPoints]
  have lo (p) (hp : p ∈ Hᶜ) : degree Q p ≤ k := by
    have := (mem_compl.mp hp)
    exact Nat.le_of_not_gt (fun h => this (hi.mpr h))
  have card : Hᶜ.card = 13 - H.card := by rw [Finset.card_compl]; rfl
  have heavy (p) (hp : p ∈ H) : degree Q p ≤ (13-H.card)/2 := by
    have b := mate_bound lin H p (by
      intro T hT pt q hq
      apply mem_compl.mpr
      intro heavyQ
      exact absent ⟨T,hT,p,pt,q,(mem_erase.mp hq).2,(mem_erase.mp hq).1.symm,hi.mp hp,hi.mp heavyQ⟩)
    rw [card] at b
    omega
  have each (T) (ht : T ∈ tri Q) : (H ∩ T).card ≤ 1 := by
    by_contra! h
    obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp h
    exact absent ⟨T,ht,p,(mem_inter.mp hp).2,q,(mem_inter.mp hq).2,ne,
      hi.mp (mem_inter.mp hp).1,hi.mp (mem_inter.mp hq).1⟩
  have maxHigh : ∑ p ∈ H, degree Q p ≤ t := by
    rw [incidence]
    calc
      _ ≤ ∑ _T ∈ tri Q, 1 := sum_le_sum each
      _ = t := by simp [t]
  have maxLow := sum_le_sum lo
  have maxPoint := sum_le_sum heavy
  simp only [sum_const, smul_eq_mul,card] at maxLow maxPoint
  have total : ∑ p : Fin 13, degree Q p = 3 * t := by
    rw [incidence]
    simp only [univ_inter]
    have sz (T : Line) (ht : T ∈ tri Q) : T.card = 3 := (mem_filter.mp ht).2
    rw [sum_congr rfl sz,sum_const,smul_eq_mul]
    exact Nat.mul_comm _ _
  have split := sum_add_sum_compl H (degree Q)
  rw [total] at split
  refine ⟨?_,?_,heavy,each,total⟩
  · change 2*t ≤ k*(13-H.card)
    rw [Nat.mul_comm k]
    omega
  · change 3*t ≤ H.card*((13-H.card)/2)+k*(13-H.card)
    rw [Nat.mul_comm k]
    omega

theorem unlinked_bounds {Q : Family} (lin : Linear Q) (k : ℕ) (absent : ¬ Linked Q k) :
    ∃ h ≤ 13, 2 * count Q 3 ≤ k * (13-h) ∧
      3 * count Q 3 ≤ h * ((13-h)/2) + k * (13-h) := by
  have b := high_point_bounds lin k absent
  exact ⟨_,card_le_univ (highPoints Q k),b.1,b.2.1⟩

/-- Covers the pure 38--56 line rows except the ten-triple boundary at 58. -/
theorem linked_of_count {Q : Family} (lin : Linear Q) (k : ℕ)
    (enough : (k = 2 ∧ 11 ≤ count Q 3) ∨ (k = 3 ∧ 16 ≤ count Q 3) ∨
      (k = 4 ∧ 19 ≤ count Q 3)) : Linked Q k := by
  by_contra absent
  obtain ⟨h,bound,low,high⟩ := unlinked_bounds lin k absent
  let j : Fin 14 := ⟨h,by omega⟩
  have limits : ∀ i : Fin 14,
      (2*(13-i.val) < 22 ∨ i.val*((13-i.val)/2)+2*(13-i.val) < 33) ∧
      (3*(13-i.val) < 32 ∨ i.val*((13-i.val)/2)+3*(13-i.val) < 48) ∧
      (4*(13-i.val) < 38 ∨ i.val*((13-i.val)/2)+4*(13-i.val) < 57) := by decide +kernel
  obtain ⟨two,three,four⟩ := limits j
  dsimp only [j] at two three four
  rcases enough with ⟨rfl,n⟩ | ⟨rfl,n⟩ | ⟨rfl,n⟩ <;> omega
end EFL13M33Three.Outside
