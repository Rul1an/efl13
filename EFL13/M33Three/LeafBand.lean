module
public import EFL13.M33Three.LeafReach
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}

def band (A : Line) (f : P → P) := A.image (fun x => ({x,f x} : Line))
variable {f : P → P}

theorem smaller (cross : Across L R) (sub : H ⊆ R) : Across L H := by
  intro x hx p hp
  exact cross x hx (near.mpr (sub (near.mp hp)))

theorem nextWide (three : L.card = 3) (pair : Pairs R) (cross : Across L R)
    (inj : Set.InjOn f ↑L) (out : ∀ x ∈ L, f x ∉ L)
    (high : ∀ x ∈ L, 8 ≤ d (R \ band L f) x) :
    Wide L (R \ band L f) := by
  intro p hp q hq pq
  obtain ⟨v,hv,m⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p,q} : Line).card < (L.image f).card by rw [card_image_of_injOn inj,three]; simp [pq])
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  refine ⟨x,hx,?_⟩
  by_contra! h
  let V := insert (f x) ({p,q} : Line)
  have size : V.card = 3 := by unfold V; rw [card_insert_of_notMem m]; simp [pq]
  have sub : V ⊆ Lᶜ := insert_subset (mem_compl.mpr (out x hx))
    (insert_subset (mem_compl.mpr hp) (singleton_subset_iff.mpr (mem_compl.mpr hq)))
  have incl : neighbours (R \ band L f) x ⊆ Lᶜ \ V := by
    intro u hu
    refine mem_sdiff.mpr ⟨smaller cross sdiff_subset x hx hu,?_⟩
    intro t
    rcases mem_insert.mp t with rfl|a
    · exact (mem_sdiff.mp (near.mp hu)).2 (mem_image.mpr ⟨x,hx,rfl⟩)
    rw [mem_insert,mem_singleton] at a
    rcases a with rfl|rfl
    · exact h.1 hu
    exact h.2 hu
  have le := (high x hx).trans ((reach (R:=R \ band L f)
    (fun _ t => pair _ (mem_sdiff.mp t).1) x).trans (card_le_card incl))
  rw [card_sdiff_of_subset sub,card_compl,Fintype.card_fin,three,size] at le
  omega

theorem rowDrop (out : ∀ x ∈ A, f x ∉ L)
    (edge : ∀ x ∈ A, ({x,f x} : Line) ∈ R) (x : P) (hx : x ∈ L) :
    d (R \ band A f) x + (if x ∈ A then 1 else 0) = d R x := by
  have val (T) (t : T ∈ band A f) (xt : x ∈ T) : x ∈ A ∧ T = {x,f x} := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp t
    have eq := (mem_insert.mp xt).resolve_right (fun k => out y hy ((mem_singleton.mp k) ▸ hx))
    subst y
    exact ⟨hy,rfl⟩
  by_cases a : x ∈ A
  · have eq : atPt (R \ band A f) x = atPt (R.erase {x,f x}) x := by
      ext T
      simp only [atPt,mem_filter,mem_erase,mem_sdiff]
      constructor
      · rintro ⟨⟨r,n⟩,p⟩
        exact ⟨⟨fun h => n (h.symm ▸ (show ({x,f x} : Line) ∈ band A f from
          mem_image.mpr ⟨x,a,rfl⟩)),r⟩,p⟩
      rintro ⟨⟨ne,r⟩,p⟩
      exact ⟨⟨r,fun h => ne (val T h p).2⟩,p⟩
    have e := dec (edge x a) x
    rw [ite_eq_left (.inl rfl)] at e
    unfold d
    rw [eq,ite_eq_left a]
    exact e
  have eq : atPt (R \ band A f) x = atPt R x := by
    apply Subset.antisymm (filter_subset_filter _ sdiff_subset)
    intro T ht
    obtain ⟨r,p⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨r,fun h => a (val T h p).1⟩,p⟩
  unfold d
  rw [eq,ite_eq_right a,Nat.add_zero]

end EFL13M33Three.Outside.Regular.Leaf
