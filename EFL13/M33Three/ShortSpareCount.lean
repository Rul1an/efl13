module
public import EFL13.M33Three.ShortSpareMove
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q : Family} {c : Line → C} {x y : P}

theorem spareCount (top : ∀ p, degree Q p ≤ 3) (lo : 11 ≤ count Q 3)
    (xy : x ≠ y) (dx : degree Q x = 0) (dy : degree Q y = 1) :
    count Q 3 = 11 ∧ ∃ v : P, v ≠ x ∧ v ≠ y ∧ degree Q v = 2 ∧
      ∀ p, p ≠ x → p ≠ y → p ≠ v → 3 ≤ degree Q p := by
  let A := (univ.erase x).erase y
  have n : A.card = 11 := by
    rw [show A = (univ.erase x).erase y from rfl,card_erase_of_mem
      (mem_erase.mpr ⟨xy.symm,mem_univ _⟩),card_erase_of_mem (mem_univ x),
      card_univ,Fintype.card_fin]
  have total : 1 + ∑ p ∈ A, degree Q p = count Q 3 * 3 := by
    have mass : ∑ p : Fin 13, degree Q p = count Q 3 * 3 := by
      rw [incidence]
      simp only [univ_inter]
      have three (U : Line) (ht : U ∈ tri Q) : U.card = 3 := (mem_filter.mp ht).2
      rw [sum_congr rfl three,sum_const,smul_eq_mul]
      rfl
    rw [← add_sum_erase _ _ (mem_univ x),← add_sum_erase _ _
      (show y ∈ univ.erase x from mem_erase.mpr ⟨xy.symm,mem_univ _⟩),dx,dy,zero_add] at mass
    exact mass
  have le := sum_le_sum (s:=A) (fun p _ => top p)
  rw [sum_const,smul_eq_mul,n] at le

  obtain ⟨v,hv,best⟩ := exists_min_image A (degree Q) (card_pos.mp (by omega))
  obtain ⟨vy,vm⟩ := mem_erase.mp hv
  have vx := (mem_erase.mp vm).1
  have lower := sum_le_sum best
  rw [sum_const,smul_eq_mul,n] at lower
  have lt : degree Q v ≤ 2 := by omega
  have bound := sum_le_sum (s:=A.erase v) (fun z _ => top z)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hv,n] at bound
  rw [← add_sum_erase _ _ hv] at total
  refine ⟨by omega,v,vx,vy,by omega,?_⟩
  intro p px py pv
  have m : p ∈ A.erase v := mem_erase.mpr ⟨pv,mem_erase.mpr ⟨py,mem_erase.mpr ⟨px,mem_univ _⟩⟩⟩
  have last := sum_le_sum (s:=(A.erase v).erase p) (fun z _ => top z)
  rw [sum_const,smul_eq_mul,card_erase_of_mem m,card_erase_of_mem hv,n] at last
  rw [← add_sum_erase _ _ m] at total
  omega

theorem spareDegree (lin : Linear Q) (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (dx : degree Q x = 0) {f : C → P} {p : P} (px : p ≠ x)
    (pos : 1 ≤ degree Q p) (m : p ∈ univ.image f) :
    d (pairs Q \ moved Q x f) p < 13 - (2 * degree Q p + 1) ∧ ({x,p} : Line) ∉ pairs Q \ moved Q x f := by
  obtain ⟨i,_,e⟩ := mem_image.mp m
  have take : ({x,p} : Line) ∈ moved Q x f := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(forced_pair lin cov px.symm).mpr ?_,by simp [px.symm]⟩,i,by rw [e]⟩
    rintro ⟨T,ht,xt,_,ge⟩
    have : 0 < degree Q x := card_pos.mpr ⟨T,mem_filter.mpr
      ⟨mem_filter.mpr ⟨ht,le_antisymm (cap _ ht) ge⟩,xt⟩⟩
    omega
  refine ⟨lt_of_lt_of_le ?_ (pairs_bound lin p pos),fun h => (mem_sdiff.mp h).2 take⟩
  apply card_lt_card
  refine ⟨filter_subset_filter _ sdiff_subset,fun rev => ?_⟩
  have j := rev (mem_filter.mpr ⟨(mem_filter.mp take).1,by simp⟩)
  exact (mem_sdiff.mp (mem_filter.mp j).1).2 take
end EFL13M33Three.Outside.Regular.Walk
