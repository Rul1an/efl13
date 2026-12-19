module
public import EFL13.M33Three.ReserveDomain
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Zero
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T F : Line} {x y h : Fin 13}

structure Data (Q : Family) : Prop where
  lin : Linear Q
  count13 : count Q 3 = 13
  flat : Flat Q
  top : ∀ p, degree Q p ≤ 4
  histogram : hist Q = (1,0,0,9,3)

theorem Data.sizes (d : Data Q) :
    (low Q 0).card = 1 ∧ (low Q 1).card = 0 ∧ (low Q 2).card = 0 ∧
    (normal Q).card = 9 ∧ (low Q 4).card = 3 := by
  simpa [hist,normal,low] using d.histogram

theorem Data.member (d : Data Q) (ht : T ∈ tri Q) (xt : x ∈ T) :
    degree Q x = 3 ∨ degree Q x = 4 := by
  have pos : 0 < degree Q x := card_pos.mpr ⟨T,mem_filter.mpr ⟨ht,xt⟩⟩
  have one : degree Q x ≠ 1 := by
    intro eq
    have := card_pos.mpr (show (low Q 1).Nonempty from ⟨x,mem_filter.mpr ⟨mem_univ _,eq⟩⟩)
    rw [d.sizes.2.1] at this
    omega
  have two : degree Q x ≠ 2 := by
    intro eq
    have := card_pos.mpr (show (low Q 2).Nonempty from ⟨x,mem_filter.mpr ⟨mem_univ _,eq⟩⟩)
    rw [d.sizes.2.2.1] at this
    omega
  have := d.top x
  omega

theorem Data.sparse (d : Data Q) (ht : T ∈ tri Q) : (low Q 4 ∩ T).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  by_contra pq
  obtain ⟨pp,pt⟩ := mem_inter.mp hp
  obtain ⟨qq,qt⟩ := mem_inter.mp hq
  have qe := mem_erase.mpr ⟨Ne.symm pq,qt⟩
  have le := d.flat T ht
  rw [← add_sum_erase _ _ pt,← add_sum_erase _ _ qe,(mem_filter.mp pp).2,(mem_filter.mp qq).2] at le
  have lower (v) (hv : v ∈ (T.erase p).erase q) : 3 ≤ degree Q v := by
    have := d.member ht (mem_erase.mp (mem_erase.mp hv).2).2
    omega
  have ge := sum_le_sum lower
  rw [sum_const,smul_eq_mul,card_erase_of_mem qe,card_erase_of_mem pt,(mem_filter.mp ht).2] at ge
  omega

structure Frame (Q : Family) (F : Line)  : Prop extends Data Q where
  ft : F ∈ tri Q
  inside : F ⊆ normal Q
  other : ∀ T ∈ tri Q, T ≠ F → (low Q 4 ∩ T).card = 1

theorem Data.frame (d : Data Q) : ∃ F, Frame Q F := by
  let G := (tri Q).filter fun T => (low Q 4 ∩ T).card = 0
  have eq (T) (ht : T ∈ tri Q) : (low Q 4 ∩ T).card +
      (if (low Q 4 ∩ T).card = 0 then 1 else 0) = 1 := by
    have := d.sparse ht
    split <;> omega
  have total := sum_congr rfl eq
  have four (p) (hp : p ∈ low Q 4) : degree Q p = 4 := (mem_filter.mp hp).2
  have n : (tri Q).card = 13 := d.count13
  rw [sum_add_distrib,← incidence,sum_congr rfl four,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,d.sizes.2.2.2.2,n,← card_filter] at total
  obtain ⟨F,shape⟩ := card_eq_one.mp (show G.card = 1 by unfold G; omega)
  obtain ⟨ft,zero⟩ := mem_filter.mp (show F ∈ G by simp [shape])
  refine ⟨F,d,ft,?_,?_⟩
  · intro p pf
    refine mem_filter.mpr ⟨mem_univ _,(d.member ft pf).resolve_right ?_⟩
    intro dp
    have := card_pos.mpr (show (low Q 4 ∩ F).Nonempty from
      ⟨p,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dp⟩,pf⟩⟩)
    omega
  intro T ht ne
  have nz : (low Q 4 ∩ T).card ≠ 0 := by
    intro h
    have mem : T ∈ G := mem_filter.mpr ⟨ht,h⟩
    exact ne (by simpa [shape] using mem)
  have := d.sparse ht
  omega
end EFL13M33Three.Outside.Regular.Zero
