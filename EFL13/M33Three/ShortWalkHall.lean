module
public import EFL13.M33Three.ShortWalkBalance
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q : Family} {c : Line → C} {x : P}

def avail (Q : Family) (c : Line → C) (x : P) (i : C) : Line :=
  insert x (univ.filter fun y => i ∉ used (tri Q) c x ∧ i ∉ used (tri Q) c y)

theorem hall (top : ∀ p, degree Q p ≤ 3) (dx : degree Q x ≤ 1)
    (small : ∀ i, (zoneOf Q c i).card ≤ 9) :
    ∃ f : C → P, Function.Injective f ∧ ∀ i, f i ∈ avail Q c x i := by
  apply (all_card_le_biUnion_card_iff_existsInjective' (avail Q c x)).mp
  intro I
  have count (p) : (used (tri Q) c p).card ≤ degree Q p := card_image_le
  by_cases big : 5 ≤ I.card
  · have incl : univ ⊆ I.biUnion (avail Q c x) := by
      intro y _
      obtain ⟨i,hi,miss⟩ := exists_mem_notMem_of_card_lt_card
        (show (used (tri Q) c x ∪ used (tri Q) c y).card < I.card by
          have := (card_union_le _ _).trans (Nat.add_le_add (count x) (count y))
          have := top y
          omega)
      exact mem_biUnion.mpr ⟨i,hi,mem_insert.mpr (.inr (mem_filter.mpr
        ⟨mem_univ _,not_or.mp (fun h => miss (mem_union.mpr h))⟩))⟩
    have le := card_le_card incl
    rw [card_univ,Fintype.card_fin] at le
    have n : I.card ≤ 6 := card_le_univ _
    omega
  by_cases two : 2 ≤ I.card
  · obtain ⟨i,hi,free⟩ := exists_mem_notMem_of_card_lt_card
      (show (used (tri Q) c x).card < I.card by have := count x; omega)
    have incl : (zoneOf Q c i)ᶜ ⊆ I.biUnion (avail Q c x) := by
      intro y hy
      refine mem_biUnion.mpr ⟨i,hi,mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,free,?_⟩))⟩
      intro h
      obtain ⟨T,ht,e⟩ := mem_image.mp h
      obtain ⟨tt,yt⟩ := mem_filter.mp ht
      exact mem_compl.mp hy (mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨tt,e⟩,yt⟩)
    have le := card_le_card incl
    rw [card_compl,Fintype.card_fin] at le
    have := small i
    omega
  by_cases pos : 0 < I.card
  · obtain ⟨i,hi⟩ := card_pos.mp pos
    have := card_pos.mpr (show (I.biUnion (avail Q c x)).Nonempty from
      ⟨x,mem_biUnion.mpr ⟨i,hi,mem_insert_self _ _⟩⟩)
    omega
  omega

def moved (Q : Family) (x : P) (f : C → P) :=
  (pairs Q).filter fun T => ∃ i, T = {x,f i}

theorem left (Q : Family) (x : P) {f : C → P} (inj : Function.Injective f) :
    d (pairs Q \ moved Q x f) x ≤ 7 := by
  let W := atPt (pairs Q \ moved Q x f) x
  have other (i : W) : ∃ y : P, y ≠ x ∧ i.val = {x,y} := by
    obtain ⟨hF,xt⟩ := mem_filter.mp i.property
    have two := (mem_filter.mp (mem_sdiff.mp hF).1).2
    have one : (i.val.erase x).card = 1 := by rw [card_erase_of_mem xt,two]
    obtain ⟨z,hz⟩ := card_eq_one.mp one
    have zz : z ∈ i.val.erase x := hz.symm ▸ mem_singleton_self _
    exact ⟨z,(mem_erase.mp zz).1,by rw [← hz,insert_erase xt]⟩
  choose v hv using other
  have iv : Function.Injective v := fun i j h => Subtype.ext (by rw [(hv i).2,(hv j).2,h])
  have incl : univ.image v ⊆ (univ.image f)ᶜ := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    apply mem_compl.mpr
    intro h
    obtain ⟨j,_,e⟩ := mem_image.mp h
    obtain ⟨p,n⟩ := mem_sdiff.mp (mem_filter.mp i.property).1
    exact n (mem_filter.mpr ⟨p,j,by rw [e,(hv i).2]⟩)
  have le := card_le_card incl
  rw [card_image_of_injective _ iv,card_univ,Fintype.card_coe,card_compl,Fintype.card_fin,
    card_image_of_injective _ inj,card_univ,Fintype.card_fin] at le
  exact le
end EFL13M33Three.Outside.Regular.Walk
