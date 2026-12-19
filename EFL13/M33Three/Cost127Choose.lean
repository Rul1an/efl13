module
public import EFL13.M33Three.Cost127Links
public import EFL13.M33Three.Cost127Patterns
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

variable {i j k v w : Fin 13}

theorem mixed_at (d : Data Q) (m : T ∈ mixed Q) (lv : v ∈ low Q 2) (vt : v ∈ T) :
    ∃ i ∈ normal Q, ∃ h ∈ low Q 4, T = {i,h,v} := by
  obtain ⟨i,ni,h,hh,r,lr,eq⟩ := mixed_edge d m
  have rt : r ∈ T := by simp [eq]
  have rv := card_le_one.mp (lone d m).le r (mem_inter.mpr ⟨lr,rt⟩) v (mem_inter.mpr ⟨lv,vt⟩)
  exact ⟨i,ni,h,hh,by rwa [← rv]⟩

theorem order (d : Data Q) :
    ∃ i j k v w p q, [i,j,k].toFinset = normal Q ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    v ∈ low Q 2 ∧ w ∈ low Q 2 ∧ v ≠ w ∧ p ∈ low Q 4 ∧ q ∈ low Q 4 ∧
    ({i,p,v} : Line) ∈ mixed Q ∧ ({j,q,w} : Line) ∈ mixed Q := by
  obtain ⟨U,hu,V,hv,v,lv,w,lw,vu,wv,vw⟩ := distinct_low d
  obtain ⟨i,ni,p,hp,eu⟩ := mixed_at d hu lv vu
  obtain ⟨j,nj,q,hq,ev⟩ := mixed_at d hv lw wv
  have ij : i ≠ j := by
    intro eq
    have same := single_normal d hu hv ni (by simp [eu]) (by simp [ev,eq])
    exact vw (card_le_one.mp (lone d hu).le v (mem_inter.mpr ⟨lv,vu⟩)
      w (mem_inter.mpr ⟨lw,same.symm ▸ wv⟩))
  obtain ⟨k,nk,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Line).card < (normal Q).card by rw [card_pair ij,d.sizes.2.1]; decide)
  have ik : i ≠ k := fun e => out (by simp [e])
  have jk : j ≠ k := fun e => out (by simp [e])
  refine ⟨i,j,k,v,w,p,q,?_,ij,ik,jk,lv,lw,vw,hp,hq,eu ▸ hu,ev ▸ hv⟩
  have e : [i,j,k].toFinset = ({i,j,k} : Line) := by simp
  rw [e]
  apply eq_of_subset_of_card_le (insert_subset ni (insert_subset nj (singleton_subset_iff.mpr nk)))
  rw [card_insert_of_notMem (by simp [ij,ik]),card_pair jk,d.sizes.2.1]

theorem miss_pure (d : Data Q) (m : T ∈ mixed Q) (px : Pure Q x) : x ∉ T := by
  intro xt
  have tt := (mem_filter.mp m).1
  have := partition d tt
  have := px.2 T tt xt
  have := lone d m
  have := (mem_filter.mp m).2
  omega

theorem third_mixed (d : Data Q) (nk : k ∈ normal Q) :
    ∃ r ∈ low Q 4, ∃ u ∈ low Q 2, ({k,r,u} : Line) ∈ mixed Q := by
  obtain ⟨T,m,kt⟩ := meets d nk
  obtain ⟨i,ni,h,hh,v,lv,eq⟩ := mixed_edge d m
  have it : i ∈ T := by simp [eq]
  have ik := card_le_one.mp (mem_filter.mp m).2.le i (mem_inter.mpr ⟨ni,it⟩)
    k (mem_inter.mpr ⟨nk,kt⟩)
  exact ⟨h,hh,v,lv,by rwa [← ik,← eq]⟩
end EFL13M33Three.Outside.Regular.Cost127
