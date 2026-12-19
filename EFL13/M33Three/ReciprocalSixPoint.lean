module
public import EFL13.M33Three.ReciprocalWindow
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Finset
set_option maxHeartbeats 4800000
variable {Q : Family}
def score20 (Q : Family) (T : Line) := ∑ x ∈ T, degree Q x

theorem sum20 (t : count Q 3 = 20) : ∑ x : Fin 13, degree Q x = 60 := by
  rw [incidence]
  simp only [univ_inter]
  have sz (T : Line) (ht : T ∈ tri Q) : T.card = 3 := (mem_filter.mp ht).2
  rw [sum_congr rfl sz,sum_const,smul_eq_mul]
  change count Q 3 * 3 = 60
  omega

theorem sixSum (lin : Linear Q) {p : Fin 13} (six : degree Q p = 6) (f : Fin 13 → ℕ) :
    (∑ T ∈ (tri Q).filter (p ∈ ·), ∑ x ∈ T.erase p, f x) + f p = ∑ x, f x := by
  let S := (tri Q).filter (p ∈ ·)
  have size (L) (h : L ∈ S) : (L.erase p).card = 2 := by
    obtain ⟨lt,pl⟩ := mem_filter.mp h
    rw [card_erase_of_mem pl, (mem_filter.mp lt).2]
  have dis (L) (h : L ∈ S) (M) (j : M ∈ S) (ne : L ≠ M) : Disjoint (L.erase p) (M.erase p) :=
    EFL13M33Three.punctured_disjoint lin p (mem_filter.mp (mem_filter.mp h).1).1
      (mem_filter.mp (mem_filter.mp j).1).1 (mem_filter.mp h).2 (mem_filter.mp j).2 ne
  have sub : S.biUnion (fun L => L.erase p) ⊆ (univ : Line).erase p := by
    intro x h
    obtain ⟨L,_,xl⟩ := mem_biUnion.mp h
    exact mem_erase.mpr ⟨(mem_erase.mp xl).1,mem_univ _⟩
  have card : S.card = 6 := six
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_biUnion dis, sum_congr rfl size, sum_const, smul_eq_mul,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin,card])
  rw [← sum_erase_add _ _ (mem_univ p),← eq,sum_biUnion dis]

theorem tightStar (lin : Linear Q) (t : count Q 3 = 20) {p : Fin 13} (six : degree Q p = 6)
    (bound : ∀ T ∈ tri Q, score20 Q T ≤ 15) :
    ∀ T ∈ tri Q, p ∈ T → score20 Q T = 15 := by
  let S := (tri Q).filter (p ∈ ·)
  have size : S.card = 6 := six
  have eq (T : Line) (m : T ∈ S) : score20 Q T = (∑ x ∈ T.erase p, degree Q x) + 6 := by
    rw [← six,sum_erase_add _ _ (mem_filter.mp m).2];rfl
  have total : ∑ T ∈ S, score20 Q T = 90 := by
    rw [sum_congr rfl eq,sum_add_distrib,sum_const,smul_eq_mul,size]
    have h := sixSum lin six (degree Q)
    rw [sum20 t,six] at h
    unfold S
    omega
  intro T m pt
  by_contra bad
  have b := sum_lt_sum (s := S) (f := score20 Q) (g := fun _ => 15)
    (fun U h => bound U (mem_filter.mp h).1)
    ⟨T,mem_filter.mpr ⟨m,pt⟩,lt_of_le_of_ne (bound T m) bad⟩
  rw [total,sum_const,smul_eq_mul,size] at b
  omega

theorem sixGood (lin : Linear Q) (t : count Q 3 = 20) {p : Fin 13} (six : degree Q p = 6)
    (bound : ∀ T ∈ tri Q, score20 Q T ≤ 15) :
    ∃ T ∈ tri Q, p ∈ T ∧ ∃ x ∈ T.erase p, degree Q x = 5 := by
  by_contra! no
  let S := (tri Q).filter (p ∈ ·)
  have size : S.card = 6 := six
  let f := fun x => degree Q x * degree Q x
  have sq (T : Line) (m : T ∈ S) : ∑ x ∈ T.erase p, f x = 45 := by
    obtain ⟨u,v⟩ := mem_filter.mp m
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (show (T.erase p).card = 2 by
      rw [card_erase_of_mem v,(mem_filter.mp u).2])
    have add := tightStar lin t six bound T u v
    unfold score20 at add
    rw [← sum_erase_add _ _ v,eq,six] at add
    have a := no T u v x (by rw [eq];simp)
    have b := no T u v y (by rw [eq];simp)
    have := degree_le_six lin x
    have ly := degree_le_six lin y
    rw [eq]
    simp only [sum_insert (show x ∉ ({y} : Line) by simp [ne]),sum_singleton] at add ⊢
    rcases (show degree Q x = 6 ∧ degree Q y = 3 ∨ degree Q x = 3 ∧ degree Q y = 6 by omega)
      with ⟨i,j⟩|⟨i,j⟩ <;> simp [f,i,j]
  have energy := sixSum lin six f
  rw [sum_congr (rfl : S = S) sq,sum_const,smul_eq_mul,size] at energy
  have upper := sum_le_sum bound
  unfold score20 at upper
  rw [all_scores,sum_const,smul_eq_mul] at upper
  change (∑ x, f x) ≤ count Q 3 * 15 at upper
  rw [t] at upper
  have eq : f p = 36 := by simp [f,six]
  omega
end EFL13M33Three.Outside
