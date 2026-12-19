module
public import EFL13.M33Three.LeafPadLayout
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Pad
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {p q : P} {D : Finset C} {J : Finset (C ⊕ C)}
variable {F M V W : Line}

variable {T : Line}
def rest (Q : Family) (F L M : Line) := ((tri Q \ frame Q F).erase L).erase M

theorem Layout.size (s : Layout Q F L M) (lin : Linear Q) (t : count Q 3 = 11) :
    (rest Q F L M).card = 2 := by
  change (tri Q).card = 11 at t
  rw [rest,card_erase_of_mem (mem_erase.mpr ⟨s.ne.symm,s.b⟩),card_erase_of_mem s.a,
      card_sdiff_of_subset (show frame Q F ⊆ tri Q from filter_subset _ _),
      (frameInfo lin s.plane).1,t]

theorem Layout.inside (s : Layout Q F L M) (h : T ∈ rest Q F L M) :
    T ∈ tri Q ∧ T ≠ L ∧ T ≠ M ∧ T ⊆ Fᶜ := by
  obtain ⟨nm,h'⟩ := mem_erase.mp h
  obtain ⟨nl,k⟩ := mem_erase.mp h'
  exact ⟨(mem_sdiff.mp k).1,nl,nm,s.other T k nl nm⟩

theorem avoid (zero : degree Q p = 0) (h : T ∈ tri Q) : p ∉ T := by
  intro pt
  have : 0 < degree Q p := card_pos.mpr ⟨T,mem_filter.mpr ⟨h,pt⟩⟩
  omega

theorem zone (pl : Plane Q F) (zero : degree Q p = 0) (lin : Linear Q) :
    (Fᶜ.erase p).card = 5 := by
  have out : p ∈ Fᶜ := by
    apply mem_compl.mpr
    intro pf
    have := (frameInfo lin pl).2 p pf
    have m := remainder (Q:=Q) (F:=F) p
    omega
  rw [card_erase_of_mem out,card_compl,Fintype.card_fin,pl.1]

theorem Layout.tags (s : Layout Q F L M) (lin : Linear Q) (zero : degree Q p = 0)
    (top : ∀ x, degree Q x ≤ 4) (t : count Q 3 = 11) : TagSizes F L M := by
  have l := (mem_sdiff.mp s.a).1
  have m := (mem_sdiff.mp s.b).1
  have width (T : Line) (ht : T ∈ tri Q) (n : (F ∩ T).card = 1) : (Fᶜ ∩ T).card = 2 := by
    have e : Fᶜ ∩ T = T \ F := by ext; simp [and_comm]
    have := card_inter_add_card_sdiff T F
    rw [e]
    rw [inter_comm] at n
    have := (mem_filter.mp ht).2
    omega
  refine ⟨s.plane.1,s.first,s.second,width L l s.first,width M m s.second,disjoint_left.mpr ?_⟩
  intro x xl xm
  by_cases xf : x ∈ F
  · have sub : ({L,M} : Family) ⊆ atPt (tri Q \ frame Q F) x :=
      insert_subset (mem_filter.mpr ⟨s.a,xl⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨s.b,xm⟩))
    have n := card_le_card sub
    rw [card_insert_of_notMem (by simp [s.ne]),card_singleton] at n
    have := remainder (Q:=Q) (F:=F) x
    have := (frameInfo lin s.plane).2 x xf
    have := top x
    change 1 + 1 ≤ d (tri Q \ frame Q F) x at n
    omega
  have xp : x ≠ p := fun e => avoid zero l (e ▸ xl)
  let Y := (Fᶜ.erase p).erase x
  have n : Y.card = 4 := by
    unfold Y
    rw [card_erase_of_mem (mem_erase.mpr ⟨xp,mem_compl.mpr xf⟩),zone s.plane zero lin]
  have sub (T) (h : T ∈ rest Q F L M) : T ⊆ Y := by
    obtain ⟨ht,nl,nm,out⟩ := s.inside h
    intro y hy
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨fun e => avoid zero ht (e ▸ hy),out hy⟩⟩
    rintro rfl
    have sub : ({T,L,M} : Family) ⊆ atPt (tri Q) y :=
      insert_subset (mem_filter.mpr ⟨ht,hy⟩) (insert_subset (mem_filter.mpr ⟨l,xl⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨m,xm⟩)))
    have h := (card_le_card sub).trans (s.outside y (mem_compl.mpr xf))
    simp [nl,nm,s.ne] at h
  obtain ⟨A,B,ne,eq⟩ := card_eq_two.mp (s.size lin t)
  have a : A ∈ rest Q F L M := by simp [eq]
  have b : B ∈ rest Q F L M := by simp [eq]
  obtain ⟨aq,an⟩ := mem_filter.mp (s.inside a).1
  obtain ⟨bq,bn⟩ := mem_filter.mp (s.inside b).1
  have := lin A aq B bq ne
  have := card_union_add_card_inter A B
  have := card_le_card (union_subset (sub A a) (sub B b))
  omega

end Pad
end EFL13M33Three.Outside.Regular.Leaf
