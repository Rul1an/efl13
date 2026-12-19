module
public import EFL13.M33Three.ReserveAssign
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Reserve
open EFL13Geometry EFL13Completion EFLFan Finset Single
variable {Q A S R M : Family} {T L : Line} {x y z : Fin 13}

theorem other_line (dx : degree Q x = 2) (lt : L ∈ tri Q) (xl : x ∈ L) :
    ∃ B ∈ tri Q, B ≠ L ∧ x ∈ B ∧ support Q x ⊆ L ∪ B := by
  let G := atPt (tri Q) x
  have lg : L ∈ G := mem_filter.mpr ⟨lt,xl⟩
  have sz : G.card = 2 := dx
  obtain ⟨B,hb,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({L} : Family).card < G.card by rw [sz]; simp)
  have bl : B ≠ L := by simpa using ne
  have eq : G = {B,L} :=
    (eq_of_subset_of_card_le (insert_subset hb (singleton_subset_iff.mpr lg))
      (by rw [sz,card_pair bl])).symm
  refine ⟨B,(mem_filter.mp hb).1,bl,(mem_filter.mp hb).2,?_⟩
  intro p hp
  obtain ⟨U,hu,pu⟩ := mem_biUnion.mp hp
  change U ∈ G at hu
  rw [eq,mem_insert,mem_singleton] at hu
  change p ∈ U at pu
  rcases hu with rfl|rfl
  · exact mem_union_right _ pu
  exact mem_union_left _ pu

theorem common_bound (lin : Linear Q) (dx : degree Q x = 2) (dz : degree Q z = 2)
    (xz : x ≠ z) (lt : L ∈ tri Q) (xl : x ∈ L) (zl : z ∈ L) :
    (support Q x ∩ support Q z).card ≤ 4 := by
  obtain ⟨B,hb,bl,xb,sx⟩ := other_line dx lt xl
  obtain ⟨C,hc,_,zc,sz⟩ := other_line dz lt zl
  have ne : B ≠ C := by
    rintro rfl
    exact neighbour lin lt xl zl xz (mem_erase.mpr ⟨bl,hb⟩) xb zc
  have sub : support Q x ∩ support Q z ⊆ L ∪ (B ∩ C) := by
    rw [union_inter_distrib_left]
    exact inter_subset_inter sx sz
  have one := lin B (mem_filter.mp hb).1 C (mem_filter.mp hc).1 ne
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [(mem_filter.mp lt).2] at le
  omega

theorem union_six (b : Balanced Q)
    (bd : (support Q x ∩ support Q z).card ≤ 4)
    (sub : low Q 2 ⊆ support Q x ∩ support Q z) :
    6 ≤ (helpers Q x ∪ helpers Q z).card := by
  let D := support Q x ∩ support Q z
  have lo : low Q 2 ⊆ D \ normal Q := by
    intro p hp
    exact mem_sdiff.mpr ⟨sub hp,by simp [normal,(mem_filter.mp hp).2]⟩
  have ge := card_le_card lo
  rw [b.twos] at ge
  have sm := card_sdiff_add_card_inter D (normal Q)
  rw [inter_comm] at sm
  have eq : helpers Q x ∪ helpers Q z = normal Q \ D := by
    ext; simp [helpers,D]; tauto
  rw [eq]
  have h := card_sdiff_add_card_inter (normal Q) D
  rw [seven b] at h
  change D.card ≤ 4 at bd
  omega
end EFL13M33Three.Outside.Regular.Reserve
