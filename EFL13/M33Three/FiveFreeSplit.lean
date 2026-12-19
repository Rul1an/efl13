module
public import EFL13.Geometry

@[expose] public section
namespace EFL13M33Three.FiveFree
open Finset

/-- Split eight points into two rainbow groups of four. Every doubleton
has one representative in each group. Singletons fill any vacancies. -/
theorem halves {C : Type} [DecidableEq C] (f : Fin 8 → C)
    (fib : ∀ c, (univ.filter fun p => f p = c).card ≤ 2) :
    ∃ A B : Finset (Fin 8), A.card = 4 ∧ B.card = 4 ∧ Disjoint A B ∧
      A ∪ B = univ ∧ Set.InjOn f A ∧ Set.InjOn f B := by
  classical
  let I := univ.image f
  have pick (c : C) : ∃ p, c ∈ I → f p = c := by
    by_cases h : c ∈ I
    · obtain ⟨p,_,e⟩ := mem_image.mp h
      exact ⟨p,fun _ => e⟩
    exact ⟨0,fun m => (h m).elim⟩
  choose r hr using pick
  let S := I.image r
  let T := univ \ S
  have c8 : (univ : Finset (Fin 8)).card = 8 := by decide
  have split : T.card + S.card = 8 := (card_sdiff_add_card_eq_card (subset_univ S)).trans c8
  have injS : Set.InjOn f S := by
    intro x h y k e
    obtain ⟨a,i,rfl⟩ := mem_image.mp h
    obtain ⟨b,j,rfl⟩ := mem_image.mp k
    exact congrArg r ((hr a i).symm.trans (e.trans (hr b j)))
  have injT : Set.InjOn f T := by
    intro x h y k e
    by_contra ne
    have i : f x ∈ I := mem_image.mpr ⟨x,mem_univ _,rfl⟩
    have a : r (f x) ∈ S := mem_image.mpr ⟨_,i,rfl⟩
    have nx : x ≠ r (f x) := fun eq => (mem_sdiff.mp h).2 (eq.symm ▸ a)
    have ny : y ≠ r (f x) := fun eq => (mem_sdiff.mp k).2 (eq.symm ▸ a)
    have sub : ({x,y,r (f x)} : Finset (Fin 8)) ⊆ univ.filter (fun p => f p = f x) := by
      intro p m
      simp only [mem_insert,mem_singleton] at m
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases m with rfl|rfl|rfl
      · rfl
      · exact e.symm
      · exact hr _ i
    have le := (card_le_card sub).trans (fib _)
    simp [nx,ny,ne] at le
  let D := S.filter fun p => f p ∈ T.image f
  have incl : D.image f ⊆ T.image f := by
    intro c m
    obtain ⟨p,h,rfl⟩ := mem_image.mp m
    exact (mem_filter.mp h).2
  have need : D.card ≤ T.card := by
    have h := (card_le_card incl).trans card_image_le
    rw [card_image_of_injOn (injS.mono (show (D : Set (Fin 8)) ⊆ S from fun _ m => (mem_filter.mp m).1))] at h
    exact h
  have avail : T.card ≤ S.card := by
    have sub : T.image f ⊆ S.image f := by
      intro c m
      obtain ⟨x,_,rfl⟩ := mem_image.mp m
      have i : f x ∈ I := mem_image.mpr ⟨x,mem_univ _,rfl⟩
      exact mem_image.mpr ⟨r (f x),mem_image.mpr ⟨_,i,rfl⟩,hr _ i⟩
    have h := (card_le_card sub).trans card_image_le
    rw [card_image_of_injOn injT] at h
    exact h
  have ds : D ⊆ S := filter_subset _ _
  have plenty : 4-D.card ≤ (S \ D).card := by rw [card_sdiff_of_subset ds];omega
  obtain ⟨V,v,vn⟩ := exists_subset_card_eq plenty
  let A := D ∪ V
  have dv : Disjoint D V :=
    disjoint_left.mpr fun _ m n => (mem_sdiff.mp (v n)).2 m
  have sz : A.card = 4 := by rw [show A = D ∪ V from rfl,card_union_of_disjoint dv,vn];omega
  have part : A ⊆ S := union_subset ds (v.trans sdiff_subset)
  refine ⟨A,univ \ A,sz,by rw [card_sdiff_of_subset (subset_univ A),sz,c8],
    disjoint_left.mpr (fun _ m n => (mem_sdiff.mp n).2 m),by ext p;simp,
    injS.mono (show (A : Set (Fin 8)) ⊆ S from fun _ h => part h),?_⟩
  intro x h y k e
  have left (a b) (ha : a ∉ A) (hs : a ∈ S) (eq : f a = f b) : b ∈ S := by
    by_contra bad
    exact ha (mem_union.mpr (.inl (mem_filter.mpr ⟨hs,mem_image.mpr
      ⟨b,mem_sdiff.mpr ⟨mem_univ _,bad⟩,eq.symm⟩⟩)))
  by_cases xs : x ∈ S
  · exact injS xs (left x y (mem_sdiff.mp h).2 xs e) e
  have ys : y ∉ S := fun p => xs (left y x (mem_sdiff.mp k).2 p e.symm)
  exact injT (mem_sdiff.mpr ⟨mem_univ _,xs⟩) (mem_sdiff.mpr ⟨mem_univ _,ys⟩) e

end EFL13M33Three.FiveFree
