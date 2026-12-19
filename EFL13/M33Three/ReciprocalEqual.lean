module
public import EFL13.M33Three.ReciprocalGreedy
public import EFL13.M33Three.ReciprocalList
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion Finset NineSplit FourRepair
set_option maxHeartbeats 4200000
variable {Q : Family}
theorem at39 (lin : Linear Q) (t : count Q 3 = 20)
    (bound : ∀ T ∈ tri Q, 39 ≤ weight60 Q T) {T : Line} (ht : T ∈ tri Q) :
    ∃ a b c, Centre60 Q T a b c ∧ degree Q a = 5 ∧ degree Q b = 5 ∧ degree Q c = 4 := by
  have eq : weight60 Q T = 39 := by
    by_contra h
    have le := sum_lt_sum bound ⟨T,ht,lt_of_le_of_ne (bound T ht) (Ne.symm h)⟩
    have card : (tri Q).card = 20 := t
    rw [sum_const,smul_eq_mul,card] at le
    have := total60 Q
    omega
  obtain ⟨a,b,c,ab,ac,bc,e,lo,hi⟩ := ordered60 ht
  have pos : 0 < degree Q c := card_pos.mpr ⟨T,mem_filter.mpr ⟨ht,by simp [e]⟩⟩
  have z := hits_exact lin ht
  have sum3 (f : Fin 13 → ℕ) : (∑ x ∈ T, f x) = f a + f b + f c := by
    simp [e,ab,ac,bc,Nat.add_assoc]
  unfold weight60 at eq
  rw [sum3] at eq z
  have h : Centre60 Q T a b c :=
    ⟨ht,ab,ac,bc,e,⟨lo,hi⟩,pos,degree_le_six lin a,by rw [eq,t],z⟩
  refine ⟨a,b,c,h,?_⟩
  have m := h.classified (by omega) (by omega)
  rw [t] at m
  simp only [allowed60,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  rcases m with m|m|m|m|m|m|m <;> obtain ⟨i,j,k,_⟩ := m <;> rw [i,j,k] at eq <;> omega

def lows60 (Q : Family) : Line := univ.filter (fun x => degree Q x = 4)
theorem low60 {x : Fin 13} : x ∈ lows60 Q ↔ degree Q x = 4 := by simp [lows60]

theorem equal60 (lin : Linear Q) (cov : Covers Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 20)
    (bound : ∀ T ∈ tri Q, 39 ≤ weight60 Q T) : Colorable Q := by
  let L := lows60 Q
  have single (T) (ht : T ∈ tri Q) : (L ∩ T).card = 1 := by
    obtain ⟨a,b,c,h,i,j,k⟩ := at39 lin t bound ht
    have eq : L ∩ T = {c} := by
      ext x
      simp only [L,mem_inter,low60,h.shape,mem_insert,mem_singleton]
      grind
    rw [eq,card_singleton]
  have five : L.card = 5 := by
    have v := incidence Q L
    have f (x) (hx : x ∈ L) : degree Q x = 4 := low60.mp hx
    have card : (tri Q).card = 20 := t
    rw [sum_congr rfl f,sum_congr rfl single,sum_const,sum_const,smul_eq_mul,smul_eq_mul,card] at v
    omega
  have other (x) (n : x ∉ L) : degree Q x = 5 := by
    have size : Lᶜ.card = 8 := by rw [card_compl,Fintype.card_fin,five]
    have count' (T) (h : T ∈ tri Q) : (Lᶜ ∩ T).card = 2 := by
      have e : Lᶜ ∩ T = T \ L := by ext;simp [and_comm]
      rw [e]
      have v := card_sdiff_add_card_inter T L
      rw [inter_comm, single T h,(mem_filter.mp h).2] at v
      omega
    have limit (p) (_hp : p ∈ Lᶜ) : degree Q p ≤ 5 := by
      by_contra! high
      obtain ⟨T,m⟩ := card_pos.mp (show 0 < degree Q p by omega)
      obtain ⟨ht,pt⟩ := mem_filter.mp m
      obtain ⟨a,b,c,h,i,j,k⟩ := at39 lin t bound ht
      simp only [h.shape,mem_insert,mem_singleton] at pt
      rcases pt with rfl|rfl|rfl <;> omega
    have ex := mem_compl.mpr n
    by_contra d
    have le := sum_lt_sum limit ⟨x,ex,lt_of_le_of_ne (limit x ex) d⟩
    have card : (tri Q).card = 20 := t
    rw [incidence,sum_congr rfl count',sum_const,sum_const,smul_eq_mul,smul_eq_mul,size,card] at le
    omega
  have only (x) (m : x ∈ L) : adj Q x = L.erase x := by
    have dx := low60.mp m
    have size := adj_size lin cov cap x
    apply Eq.symm
    apply eq_of_subset_of_card_le _ (by rw [card_erase_of_mem m];omega)
    intro y hy
    obtain ⟨ne,yl⟩ := mem_erase.mp hy
    by_contra miss
    obtain ⟨T,ht,xt,yt⟩ := has_triple cov cap ne.symm miss
    have sub : ({x,y} : Line) ⊆ L ∩ T := insert_subset (mem_inter.mpr ⟨m,xt⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨yl,yt⟩))
    have v := card_le_card sub
    rw [card_pair ne.symm,single T ht] at v
    omega
  refine join60 lin cov sz cap ?_ five (fun _ m => (low60.mp m).le) ?_
  · intro M m
    obtain ⟨a,b,c,h,i,j,k⟩ := at39 lin t bound m
    simp [h.shape,h.ab,h.ac,h.bc,i,j,k]
  intro M m size n x xm
  apply le_of_eq
  apply Eq.symm
  apply other
  intro xl
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (M.erase x).card = 1 by rw [card_erase_of_mem xm,size])
  have ne := (mem_erase.mp (show y ∈ M.erase x by rw [hy];simp)).1
  have eq : ({x,y} : Line) = M := by rw [← hy,insert_erase xm]
  have yx := adj_iff.mpr ⟨ne.symm,show ({x,y} : Line) ∈ Q from eq.symm ▸ m⟩
  rw [only x xl] at yx
  apply n
  exact mem_powersetCard.mpr ⟨by rw [← eq]; exact insert_subset xl (singleton_subset_iff.mpr (mem_erase.mp yx).2),size⟩
end EFL13M33Three.Outside
