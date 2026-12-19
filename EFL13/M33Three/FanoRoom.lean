module
public import EFL13.M33Three.FanoSplit
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q : Family} {B L M : Line} {p : Fin 13}

theorem contained (ht : L ∈ withinSet Q B) : L ∈ Q :=
  (mem_filter.mp (mem_filter.mp ht).1).1

theorem reach (lin : Linear Q) (B : Line) (p : Fin 13) (pos : 0 < degree (withinSet Q B) p) :
    support (withinSet Q B) p ⊆ B ∧
    (support (withinSet Q B) p).card = 2 * degree (withinSet Q B) p + 1 ∧
    p ∈ support (withinSet Q B) p := by
  have sub : withinSet Q B ⊆ Q := fun _ h => contained h
  have la : Linear (withinSet Q B) := fun T ht U hu => lin T (sub ht) U (sub hu)
  obtain ⟨T,ht⟩ := card_pos.mp pos
  refine ⟨?_,support_size la p pos,mem_biUnion.mpr ⟨T,ht,(mem_filter.mp ht).2⟩⟩
  intro z hz
  obtain ⟨T,ht,zt⟩ := mem_biUnion.mp hz
  exact (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).2 zt

theorem extra (lin : Linear Q) (lq : L ∈ Q) (out : L ∉ withinSet Q B)
    (pl : p ∈ L) (wide : 2 ≤ (B ∩ L).card) :
    ∃ z ∈ B \ support (withinSet Q B) p, z ∈ L.erase p := by
  obtain ⟨z,zh,nz⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p} : Line).card < (B ∩ L).card by rw [card_singleton]; omega)
  obtain ⟨zb,zl⟩ := mem_inter.mp zh
  have zp : z ≠ p := by simpa using nz
  refine ⟨z,mem_sdiff.mpr ⟨zb,?_⟩,mem_erase.mpr ⟨zp,zl⟩⟩
  intro zs
  obtain ⟨T,ht,zt⟩ := mem_biUnion.mp zs
  obtain ⟨ta,pt⟩ := mem_filter.mp ht
  have t := (mem_filter.mp ta).1
  exact disjoint_left.mp (punctured_disjoint lin p lq (contained t) pl pt (fun e => out (e.symm ▸ t)))
    (mem_erase.mpr ⟨zp,zl⟩) (mem_erase.mpr ⟨zp,zt⟩)

theorem at_most_one (lin : Linear Q) (b : B.card = 6)
    (d : degree (withinSet Q B) p = 2)
    (lq : L ∈ Q) (out : L ∉ withinSet Q B) (pl : p ∈ L) (wide : 2 ≤ (B ∩ L).card)
    (mq : M ∈ Q) (out' : M ∉ withinSet Q B) (pm : p ∈ M) (wide' : 2 ≤ (B ∩ M).card) : L = M := by
  obtain ⟨sub,sz,_⟩ := reach lin B p (by omega)
  have size : (B \ support (withinSet Q B) p).card = 1 := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨x,hx,xl⟩ := extra lin lq out pl wide
  obtain ⟨y,hy,ym⟩ := extra lin mq out' pm wide'
  obtain ⟨z,hz⟩ := card_eq_one.mp size
  rw [hz,mem_singleton] at hx hy
  subst x; subst y
  by_contra ne
  exact disjoint_left.mp (punctured_disjoint lin p lq mq pl pm ne) xl ym

theorem outside_meets (lin : Linear Q)
    (d : ∀ p ∈ B, degree (withinSet Q B) p = 2) (four : (withinSet Q B).card = 4)
    (lq : L ∈ Q) (out : L ∉ withinSet Q B) (wide : (B ∩ L).card = 2) :
    ∀ T ∈ withinSet Q B, (L ∩ T).card = 1 := by
  have incl : B ∩ L ⊆ B := inter_subset_left
  have all := incidence (withinSet Q B) (B ∩ L)
  rw [tri_within,sum_congr rfl (fun p hp => d p (incl hp)),sum_const,smul_eq_mul,wide] at all
  have le (T) (ht : T ∈ withinSet Q B) : ((B ∩ L) ∩ T).card ≤ 1 :=
    (card_le_card (inter_subset_inter (show B ∩ L ⊆ L from inter_subset_right) Subset.rfl)).trans
      (lin _ lq _ (contained ht) (fun e => out (e.symm ▸ ht)))
  intro T ht
  have eq : (B ∩ L) ∩ T = L ∩ T := by
    rw [inter_assoc,inter_eq_right.mpr (inter_subset_right.trans (mem_filter.mp ht).2)]
  by_contra bad
  have strict := sum_lt_sum le ⟨T,ht,lt_of_le_of_ne (le T ht) (by rwa [eq])⟩
  rw [sum_const,smul_eq_mul,four] at strict
  omega
end EFL13M33Three.Outside.Regular
