module
public import EFL13.M33Three.LeafSharpCapacity
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}
variable {F : Line}

def frame (Q : Family) (F : Line) := (tri Q).filter (· ⊆ F)

theorem frameInfo (lin : Linear Q) (pl : Plane Q F) :
    (frame Q F).card = 7 ∧ ∀ x ∈ F, d (frame Q F) x = 3 := by
  let H := frame Q F
  have sub : H ⊆ tri Q := filter_subset _ _
  have sub' : H ⊆ Q := sub.trans (filter_subset _ _)
  have th (U) (h : U ∈ H) : U.card = 3 := (mem_filter.mp (sub h)).2
  have eq : tri H = H := filter_true_of_mem th
  have linH : Linear H := fun U u V v => lin U (sub' u) V (sub' v)
  have full (x) (hx : x ∈ F) : degree H x = 3 := by
    have find (y) (hy : y ∈ F) (ne : x ≠ y) : ∃ T ∈ atPt (tri H) x, y ∈ T := by
      obtain ⟨T,t,s,a,b⟩ := pl.2 x hx y hy ne
      rw [eq]
      exact ⟨T,mem_filter.mpr ⟨mem_filter.mpr ⟨t,s⟩,a⟩,b⟩
    obtain ⟨y,hy,n⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Line).card < F.card by rw [card_singleton,pl.1]; decide)
    obtain ⟨T,t,_⟩ := find y hy (fun e => n (mem_singleton.mpr e.symm))
    have pos : 0 < degree H x := card_pos.mpr ⟨T,t⟩
    have reach : support H x = F := by
      ext z
      constructor
      · intro w
        obtain ⟨U,u,m⟩ := mem_biUnion.mp w
        have v := (mem_filter.mp u).1
        change U ∈ tri H at v
        rw [eq] at v
        exact (mem_filter.mp v).2 m
      intro hz
      by_cases ze : x = z
      · subst z
        exact mem_biUnion.mpr ⟨T,t,(mem_filter.mp t).2⟩
      obtain ⟨U,u,m⟩ := find z hz ze
      exact mem_biUnion.mpr ⟨U,u,m⟩
    have k := support_size linH x pos
    rw [reach,pl.1] at k
    omega
  have count := incidence H F
  have each (T) (t : T ∈ tri H) : (F ∩ T).card = 3 := by
    rw [eq] at t
    rw [inter_eq_right.mpr (mem_filter.mp t).2,th T t]
  rw [sum_congr rfl full,sum_congr rfl each,sum_const,sum_const,smul_eq_mul,smul_eq_mul,pl.1,eq] at count
  change H.card = 7 ∧ ∀ x ∈ F, d H x = 3
  refine ⟨by omega,?_⟩
  intro x hx
  have h := full x hx
  unfold degree at h
  rw [eq] at h
  exact h

theorem remainder (x : P) : d (tri Q \ frame Q F) x + d (frame Q F) x = degree Q x := by
  have sub : atPt (frame Q F) x ⊆ atPt (tri Q) x := filter_subset_filter _ (filter_subset _ _)
  have eq : atPt (tri Q \ frame Q F) x = atPt (tri Q) x \ atPt (frame Q F) x := by
    ext T
    simp only [atPt,mem_filter,mem_sdiff]
    tauto
  unfold d
  rw [eq,card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]
  rfl

theorem off (out : p ∉ F) : d (frame Q F) p = 0 := by
  have e : atPt (frame Q F) p = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T t
    obtain ⟨j,m⟩ := mem_filter.mp t
    exact out ((mem_filter.mp j).2 m)
  unfold d
  rw [e,card_empty]
end Sharp
end EFL13M33Three.Outside.Regular.Leaf
