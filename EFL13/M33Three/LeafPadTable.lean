module
public import EFL13.M33Three.LeafPadTags
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}
variable {F M V W : Line}

theorem Layout.inter (s : Layout Q F L M) (lin : Linear Q) (zero : degree Q p = 0)
    (tags : TagSizes F L M) (u : U ∈ rest Q F L M) :
    (F ∩ U).card = 0 ∧ (L ∩ U).card = 1 ∧ (M ∩ U).card = 1 := by
  obtain ⟨ut,nl,nm,out⟩ := s.inside u
  obtain ⟨uq,n⟩ := mem_filter.mp ut
  have l := (mem_sdiff.mp s.a).1
  have m := (mem_sdiff.mp s.b).1
  have f : Disjoint F U := disjoint_left.mpr fun _ h k => mem_compl.mp (out k) h
  have l1 := lin L (mem_filter.mp l).1 U uq nl.symm
  have m1 := lin M (mem_filter.mp m).1 U uq nm.symm
  let D := (Fᶜ ∩ L) ∪ (Fᶜ ∩ M)
  have size : D.card = 4 := by
    have d : Disjoint (Fᶜ ∩ L) (Fᶜ ∩ M) :=
      disjoint_left.mpr fun _ h k => disjoint_left.mp tags.dis (mem_inter.mp h).2 (mem_inter.mp k).2
    rw [show D = (Fᶜ ∩ L) ∪ (Fᶜ ∩ M) from rfl,card_union_of_disjoint d,tags.lo,tags.ro]
  have sub : D ∪ U ⊆ Fᶜ.erase p := by
    intro x h
    rcases mem_union.mp h with a|b
    · rcases mem_union.mp a with c|c
      · obtain ⟨e,j⟩ := mem_inter.mp c
        exact mem_erase.mpr ⟨fun eq => avoid zero l (eq ▸ j),e⟩
      obtain ⟨e,j⟩ := mem_inter.mp c
      exact mem_erase.mpr ⟨fun eq => avoid zero m (eq ▸ j),e⟩
    exact mem_erase.mpr ⟨fun eq => avoid zero ut (eq ▸ b),out b⟩
  have sub' : D ∩ U ⊆ (L ∩ U) ∪ (M ∩ U) := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    rcases mem_union.mp a with c|c
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp c).2,b⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp c).2,b⟩)
  have := (card_le_card sub').trans (card_union_le _ _)
  have := (card_le_card sub).trans (zone s.plane zero lin).le
  have := card_union_add_card_inter D U
  rw [disjoint_iff_inter_eq_empty.mp f,card_empty]
  omega

theorem Layout.colour (s : Layout Q F L M) (lin : Linear Q) (zero : degree Q p = 0)
    (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (top : ∀ x, degree Q x ≤ 4) (t : count Q 3 = 11) : Colorable Q := by
  have tags := s.tags lin zero top t
  have sizes (T) (h : T ∈ Q) : T.card = 2 ∨ T.card = 3 := by
    have := sz T h
    have := cap T h
    omega
  apply PadTable.shape_ok lin tags sizes
  intro T h
  have l := (mem_sdiff.mp s.a).1
  have m := (mem_sdiff.mp s.b).1
  rcases sizes T h with two|three
  · have ne (V) (ht : V ∈ tri Q) : V ≠ T := by
      intro e
      have := (mem_filter.mp ht).2
      rw [e] at this
      omega
    have lf := lin L (mem_filter.mp l).1 T h (ne L l)
    have mf := lin M (mem_filter.mp m).1 T h (ne M m)
    have ff := meetsOnce lin s.plane h (fun k => ne T (mem_filter.mp k).1 rfl)
    simp [PadTable.shape,two,lf,mf,ff]
  have tt : T ∈ tri Q := mem_filter.mpr ⟨h,three⟩
  by_cases inside : T ∈ frame Q F
  · simp [PadTable.shape,three,inter_eq_right.mpr (mem_filter.mp inside).2]
  by_cases nl : T = L
  · subst T; simp [PadTable.shape,three]
  by_cases nm : T = M
  · subst T; simp [PadTable.shape,three]
  have k : T ∈ rest Q F L M := mem_erase.mpr ⟨nm,mem_erase.mpr ⟨nl,mem_sdiff.mpr ⟨tt,inside⟩⟩⟩
  obtain ⟨a,b,c⟩ := s.inter lin zero tags k
  simp [PadTable.shape,three,a,b,c]

end Pad
end EFL13M33Three.Outside.Regular.Leaf
