module
public import EFL13.M33Three.FiveMoreAccess

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.More
open EFLOuter8 EFLMask Finset LL EFL13Completion
variable {F : Finset Line} {L : Line} {j : Pt ↪ Point} {D : Blocks} {f : Block → Shade}

private theorem zeroAllowed (a : Point) (z : r F L a = 0) :
    Allowed D f (part j F L a) := by
  have eq : thru (Anc F L) a = ∅ := card_eq_zero.mp z
  simp [Allowed,part,eq,Rain]

theorem threeRepair (H : SparseFrame F L j) (tab : TwoRows (projected j F))
    (sz : (light F L).card = 3) (few : (singleA F L).card ≤ 1) : Colorable F := by
  have sub : light F L ⊆ L := filter_subset _ _
  have small : (L \ light F L).card ≤ 2 := by rw [card_sdiff_of_subset sub,H.five]; omega
  obtain ⟨x,hx,y,hy,cover⟩ := coverTwo _ small H.five sdiff_subset
  have select : ∃ a ∈ light F L, ∀ b ∈ singleA F L, b = a := by
    rcases (singleA F L).eq_empty_or_nonempty with z|⟨a,ha⟩
    · obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (light F L).card)
      exact ⟨a,ha,by simp [z]⟩
    exact ⟨a,mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.le⟩,
      fun b hb => card_le_one.mp few b hb a ha⟩
  obtain ⟨a,ha,all⟩ := select
  have one : (part j F L a).card ≤ 1 := card_image_le.trans (mem_filter.mp ha).2
  obtain ⟨d,u,g,K,⟨T,slots,_⟩,ok⟩ := tab _ _ _ (legitimate H x hx) (legitimate H y hy)
    (legitimate H a (sub ha)) one
  obtain ⟨_,plan⟩ := slots.plan H sz.le
  apply plan.withStock H K
  intro b hb
  by_cases lightb : b ∈ light F L
  · have le := (mem_filter.mp lightb).2
    by_cases zero : r F L b = 0
    · exact zeroAllowed _ zero
    have e := all b (mem_filter.mpr ⟨hb,by omega⟩)
    rw [e]
    exact ok _ (by simp)
  rcases cover _ (mem_sdiff.mpr ⟨hb,lightb⟩) with rfl|rfl <;> exact ok _ (by simp)

theorem fourRepair (H : SparseFrame F L j) (tab : OneRow (projected j F))
    (sz : (light F L).card = 4) (three : (singleA F L).card = 3) : Colorable F := by
  have sub : light F L ⊆ L := filter_subset _ _
  have small : (L \ light F L).card = 1 := by rw [card_sdiff_of_subset sub,H.five]; omega
  obtain ⟨a,ha⟩ := card_eq_one.mp small
  have la : a ∈ L := sdiff_subset (show a ∈ L \ light F L by rw [ha];simp)
  obtain ⟨x,y,z,_,_,_,eq⟩ := card_eq_three.mp three
  have v (p) (hp : p ∈ singleA F L) :
      ValidRow (projected j F) (part j F L p) ∧ (part j F L p).card ≤ 1 :=
    ⟨legitimate H p (mem_filter.mp hp).1,card_image_le.trans (mem_filter.mp hp).2.le⟩
  have vx := v x (by rw [eq];simp)
  have vy := v y (by rw [eq];simp)
  have vz := v z (by rw [eq];simp)
  obtain ⟨d,u,g,K,⟨T,slots,bonus⟩,ok⟩ := tab _ _ _ _ (legitimate H a la)
    vx.1 vy.1 vz.1 vx.2 vy.2 vz.2
  obtain ⟨_,plan⟩ := slots.shareAny H bonus (by omega) (by omega)
  apply plan.withStock H K
  intro b hb
  by_cases lightb : b ∈ light F L
  · have le := (mem_filter.mp lightb).2
    by_cases zero : r F L b = 0
    · exact zeroAllowed _ zero
    have h : b ∈ singleA F L := mem_filter.mpr ⟨hb,by omega⟩
    rw [eq] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> exact ok _ (by simp)
  have h := mem_sdiff.mpr ⟨hb,lightb⟩
  rw [ha,mem_singleton] at h
  rw [h]
  exact ok _ (by simp)

end EFL13M33Three.Vacancy.Flex.More
