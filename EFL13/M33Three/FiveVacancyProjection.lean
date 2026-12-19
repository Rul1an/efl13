module
public import EFL13.M33Three.FiveVacancyLift
public import EFL13.Outer8.Projection

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset LL EFLOuter8
variable {F : Finset Line} {L M N : Line} {j : Pt ↪ Point}

structure Frame (F : Finset Line) (L : Line) (j : Pt ↪ Point) : Prop extends Scene F L where
  outside : ∀ i, j i ∉ L

def trip (B : EFLOuter8.System) := B.filter (fun t => t.card=3)
def part (j : Pt ↪ Point) (F : Finset Line) (L : Line) (a : Point) :=
  (thru (Anc F L) a).image (cut j)

theorem Frame.back (H : Frame F L j) (M : Line) : (cut j M).map j = M \ L := by
  have full : (univ : Block).map j = ext L :=
    eq_of_subset_of_card_le (by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact mem_sdiff.mpr ⟨mem_univ _,H.outside i⟩)
      (by rw [H.eight,card_map,card_univ,Fintype.card_fin])
  ext x
  constructor
  · intro h
    obtain ⟨i,m,rfl⟩ := mem_map.mp h
    exact mem_sdiff.mpr ⟨(mem_cut ..).mp m,H.outside i⟩
  · intro h
    obtain ⟨m,n⟩ := mem_sdiff.mp h
    obtain ⟨i,_,rfl⟩ := mem_map.mp (show x ∈ (univ : Block).map j by
      rw [full]; exact mem_sdiff.mpr ⟨mem_univ _,n⟩)
    exact mem_map.mpr ⟨i,(mem_cut ..).mpr m,rfl⟩

theorem Frame.size (H : Frame F L j) (M : Line) : (cut j M).card = (M \ L).card := by
  rw [← H.back,card_map]

theorem Frame.proj (H : Frame F L j) :
    projected j F = (core F L).image (cut j) := by
  ext b
  constructor
  · intro h
    obtain ⟨m,n⟩ := mem_filter.mp h
    obtain ⟨M,hm,rfl⟩ := mem_image.mp m
    rw [H.size] at n
    have ne : M ≠ L := by rintro rfl;simp at n
    have hp : M ∈ Hp F L := mem_filter.mpr ⟨hm,.inr n⟩
    exact mem_image.mpr ⟨M,mem_union.mpr ((hp_cases hp).resolve_left ne),rfl⟩
  · intro h
    obtain ⟨M,hm,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_image.mpr ⟨M,(H.coreInfo hm).1,rfl⟩,by
      rw [H.size]
      exact two_sdiff H.g hm⟩

theorem Frame.inj (H : Frame F L j) : Set.InjOn (cut j) (core F L) := by
  intro M hm N hn e
  have large := two_sdiff H.g hm
  have eq : M \ L = N \ L := by rw [← H.back,← H.back,e]
  by_contra ne
  have sub : M \ L ⊆ M ∩ N := by
    intro x h
    exact mem_inter.mpr ⟨(mem_sdiff.mp h).1,(mem_sdiff.mp (eq ▸ h : x ∈ N \ L)).1⟩
  have le := (card_le_card sub).trans (H.g.linear _ (H.coreInfo hm).1 _ (H.coreInfo hn).1 ne)
  omega

theorem Frame.limit (H : Frame F L j) (b) (h : b ∈ projected j F) : b.card ≤ 3 := by
  rw [H.proj] at h
  obtain ⟨M,hm,rfl⟩ := mem_image.mp h
  rw [H.size]
  exact (card_le_card sdiff_subset).trans (H.cap M (H.coreInfo hm).1 (H.coreInfo hm).2)

theorem Frame.triples (H : Frame F L j) :
    trip (projected j F) = (outer F L).image (cut j) := by
  unfold trip
  rw [H.proj]
  ext b
  constructor
  · intro h
    obtain ⟨m,n⟩ := mem_filter.mp h
    obtain ⟨M,hm,rfl⟩ := mem_image.mp m
    rw [H.size] at n
    rcases mem_union.mp hm with anc|out
    · have := (H.anc anc).2.2
      omega
    rw [out_sdiff out] at n
    exact mem_image.mpr ⟨M,mem_filter.mpr ⟨out,n⟩,rfl⟩
  · intro h
    obtain ⟨M,m,rfl⟩ := mem_image.mp h
    obtain ⟨out,n⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_image.mpr ⟨M,mem_union_right _ out,rfl⟩,by
      rw [H.size,out_sdiff out,n]⟩

theorem Frame.tripCount (H : Frame F L j) :
    (trip (projected j F)).card = (outer F L).card := by
  rw [H.triples]
  exact card_image_of_injOn (fun _ m _ n => H.inj (mem_union_right _ (mem_filter.mp m).1)
    (mem_union_right _ (mem_filter.mp n).1))

theorem Frame.meet (H : Frame F L j) {x : Point} (off : x ∉ L) (m : x ∈ M) (n : x ∈ N) :
    ¬ Disjoint (cut j M) (cut j N) := by
  have h : x ∈ (cut j M).map j := by rw [H.back];exact mem_sdiff.mpr ⟨m,off⟩
  obtain ⟨i,hi,rfl⟩ := mem_map.mp h
  exact not_disjoint_iff.mpr ⟨i,hi,(mem_cut ..).mpr n⟩

end EFL13M33Three.Vacancy
