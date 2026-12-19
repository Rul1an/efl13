module
public import EFL13.M33Three.LeafPentUnique
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}

structure Tray (Q : Family) (L : Line) : Prop where
  size : L.card = 4
  shape : ∃ a b u v : P, L = {a,b,u,v} ∧ degree Q a = 2 ∧ degree Q b = 2 ∧
    degree Q u = 3 ∧ (degree Q v = 3 ∧ 5 ≤ (high Q).card ∨ degree Q v = 4)

theorem Tray.hall (s : Tray Q L) (one : degree Q p = 1)
    (wide : 4 ≤ (L.biUnion (options Q c p)).card) (B : Line) (sub : B ⊆ L) :
    B.card ≤ (B.biUnion (options Q c p)).card := by
  by_cases full : B = L
  · rw [full,s.size]; exact wide
  have small := card_lt_card (show B ⊂ L from ⟨sub,fun h => full (Subset.antisymm sub h)⟩)
  rw [s.size] at small
  by_contra! fail
  have bound (z) (hz : z ∈ B) : 5 < B.card + degree Q z := by
    have le := card_le_card (show options Q c p z ⊆ B.biUnion (options Q c p) from
      fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩)
    have := quota one c z
    omega
  obtain ⟨a,b,u,v,eq,da,db,du,dv⟩ := s.shape
  have dv' : degree Q v ≤ 4 := by omega
  have incl : B ⊆ {u,v} := by
    intro z hz
    have m := sub hz
    have := bound z hz
    rw [eq] at m
    simp only [mem_insert,mem_singleton] at m ⊢
    grind
  have two := (card_le_card incl).trans (card_insert_le _ _)
  rw [card_singleton] at two
  have incl' : B ⊆ {v} := by
    intro z hz
    have := bound z hz
    exact (mem_insert.mp (incl hz)).resolve_left (by rintro rfl; omega)
  have last := card_le_card incl'
  rw [card_singleton] at last
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < B.card)
  have := bound x hx
  rw [mem_singleton.mp (incl' hx)] at this
  omega

theorem Tray.colours (s : Tray Q L) (one : degree Q p = 1)
    (wide : 4 ≤ (L.biUnion (options Q c p)).card) :
    ∃ f : P → C, Set.InjOn f ↑L ∧ ∀ x ∈ L, f x ∈ options Q c p x := by
  let D := fun x : L => options Q c p x
  have hall (Z : Finset L) : Z.card ≤ (Z.biUnion D).card := by
    have sub : Z.image Subtype.val ⊆ L := by
      intro x hx
      obtain ⟨z,_,e⟩ := mem_image.mp hx
      exact e ▸ z.property
    have h := s.hall one wide _ sub
    rw [card_image_of_injective _ Subtype.val_injective] at h
    apply h.trans
    apply card_le_card
    intro i hi
    obtain ⟨x,hx,t⟩ := mem_biUnion.mp hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨z,hz,t⟩
  obtain ⟨b,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' D).mp hall
  let f := fun x => if h : x ∈ L then b ⟨x,h⟩ else 0
  have fx (x) (hx : x ∈ L) : f x = b ⟨x,hx⟩ := dite_eq_left hx
  refine ⟨f,?_,?_⟩
  · intro x hx y hy e
    rw [fx x hx,fx y hy] at e
    exact congrArg Subtype.val (inj e)
  intro x hx
  rw [fx x hx]
  exact ok ⟨x,hx⟩

theorem paintTray (s : Tray Q L) (one : degree Q p = 1)
    (wide : 4 ≤ (L.biUnion (options Q c p)).card)
    (ok : Paint (tri Q) c) (edges : spokes p L ⊆ pairs Q) :
    ∃ b : Line → C, Valid (tri Q ∪ spokes p L) b := by
  obtain ⟨f,inj,good⟩ := s.colours one wide
  have wit (T) (h : T ∈ spokes p L) : ∃ x ∈ L, T = ({p,x} : Line) := by
    obtain ⟨x,hx,e⟩ := mem_image.mp h
    exact ⟨x,hx,e.symm⟩
  choose v hv using wit
  let b := fun T => if h : T ∈ spokes p L then f (v T h) else c T
  have old (T) (t : T ∈ tri Q) : b T = c T := by
    apply dite_eq_right
    intro h
    have := (mem_filter.mp (edges h)).2
    have := (mem_filter.mp t).2
    omega
  have free (T) (h : T ∈ spokes p L) (z : P) (zt : z ∈ T) (U) (u : U ∈ tri Q) (zu : z ∈ U) :
      b T ≠ b U := by
    obtain ⟨m,e⟩ := hv T h
    rw [old U u,show b T = f (v T h) from dite_eq_left h]
    intro eq
    have hit : f (v T h) ∈ used (tri Q) c z :=
      mem_image.mpr ⟨U,mem_filter.mpr ⟨u,zu⟩,eq.symm⟩
    apply mem_compl.mp (good _ m)
    rw [e] at zt
    simp only [mem_insert,mem_singleton] at zt
    rcases zt with rfl|rfl
    · exact mem_union_left _ hit
    exact mem_union_right _ hit
  refine ⟨b,?_⟩
  intro z T ht U hu eq
  obtain ⟨mt,pt⟩ := mem_filter.mp ht
  obtain ⟨mu,pu⟩ := mem_filter.mp hu
  rcases mem_union.mp mt with t|t <;> rcases mem_union.mp mu with u|u
  · rw [old T t,old U u] at eq
    by_contra ne
    exact ok T t U u ne ⟨z,mem_inter.mpr ⟨pt,pu⟩⟩ eq
  · exact (free U u z pu T t pt eq.symm).elim
  · exact (free T t z pt U u pu eq).elim
  have e : f (v T t) = f (v U u) := (show b T = f (v T t) from dite_eq_left t).symm.trans
    (eq.trans (show b U = f (v U u) from dite_eq_left u))
  have a := inj (hv T t).1 (hv U u).1 e
  exact (hv T t).2.trans ((congrArg (fun x => ({p,x} : Line)) a).trans (hv U u).2.symm)

end Sharp
end EFL13M33Three.Outside.Regular.Leaf
