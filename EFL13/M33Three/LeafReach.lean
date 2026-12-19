module
public import EFL13.M33Three.ShortLeafTable
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}

def neighbours (R : Family) (x : P) := univ.filter (fun y : P => ({x,y} : Line) ∈ R)
@[simp] theorem near {x y : P} : y ∈ neighbours R x ↔ ({x,y} : Line) ∈ R := by simp [neighbours]

def Across (L : Line) (R : Family) := ∀ x ∈ L, neighbours R x ⊆ Lᶜ
def Wide (L : Line) (R : Family) := ∀ p ∉ L, ∀ q ∉ L, p ≠ q →
  ∃ x ∈ L, p ∈ neighbours R x ∨ q ∈ neighbours R x
def Many (L : Line) (H : Family) (c : Line → C) (i : C) :=
  4 ≤ (Lᶜ.filter fun p => i ∉ used H c p).card

theorem reach (pair : Pairs R) (x : P) : d R x ≤ (neighbours R x).card := by
  let W := atPt R x
  have other (k : W) : ∃ p : P, k.val = {x,p} := by
    obtain ⟨r,t⟩ := mem_filter.mp k.property
    have n : (k.val.erase x).card = 1 := by rw [card_erase_of_mem t,pair _ r]
    obtain ⟨p,hp⟩ := card_eq_one.mp n
    exact ⟨p,by rw [← hp,insert_erase t]⟩
  choose v hv using other
  have inj : Function.Injective v := fun a b eq => Subtype.ext (by rw [hv a,hv b,eq])
  have sub : univ.image v ⊆ neighbours R x := by
    intro p hp
    obtain ⟨k,_,rfl⟩ := mem_image.mp hp
    exact near.mpr ((hv k) ▸ (mem_filter.mp k.property).1)
  have le := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at le
  exact le

theorem column (three : L.card = 3) (pair : Pairs R) (cross : Across L R)
    (openC : Many L H c i) (sub : A ⊆ L) (high : ∀ x ∈ A, 8 ≤ d R x)
    (wide : A = L → Wide L R) :
    ∃ f : P → P, Set.InjOn f ↑A ∧ ∀ x ∈ A,
      f x ∉ L ∧ ({x,f x} : Line) ∈ R ∧ i ∉ used H c (f x) := by
  let D := Lᶜ.filter (fun p => i ∉ used H c p)
  let B := fun a : A => neighbours R a.val ∩ D
  have size : 4 ≤ D.card := openC
  have hall : ∀ I : Finset A, I.card ≤ (I.biUnion B).card := by
    intro I
    have small : I.card ≤ 3 := (card_le_univ I).trans (by
      rw [Fintype.card_coe]; exact (card_le_card sub).trans three.le)
    by_cases full : I.card = 3
    · have eq : A = L := eq_of_subset_of_card_le sub (by
        have := card_le_univ I; rw [Fintype.card_coe] at this; omega)
      have all : I = univ := eq_of_subset_of_card_le (subset_univ _) (by
        rw [card_univ,Fintype.card_coe,full,eq,three])
      by_contra! fail
      have left := le_card_sdiff (t:=D) (s:=I.biUnion B)
      obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < (D \ I.biUnion B).card by omega)
      have inD {y} (h : y ∈ D \ I.biUnion B) : y ∉ L :=
        mem_compl.mp (mem_filter.mp (mem_sdiff.mp h).1).1
      obtain ⟨x,hx,t⟩ := wide eq p (inD hp) q (inD hq) ne
      let a : A := ⟨x,eq.symm ▸ hx⟩
      have m : a ∈ I := all.symm ▸ mem_univ a
      have no {y} (h : y ∈ D \ I.biUnion B) : y ∉ neighbours R x := fun hy =>
        (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨a,m,mem_inter.mpr ⟨hy,(mem_sdiff.mp h).1⟩⟩)
      exact t.elim (no hp) (no hq)
    by_cases zero : I.card = 0
    · omega
    obtain ⟨a,ma⟩ := card_pos.mp (by omega : 0 < I.card)
    have le := card_le_card (show neighbours R a ∩ D ⊆ I.biUnion B from
      fun _ h => mem_biUnion.mpr ⟨a,ma,h⟩)
    have u := card_le_card (show neighbours R a ∪ D ⊆ Lᶜ from
      union_subset (cross a (sub a.property)) (filter_subset _ _))
    rw [card_compl,Fintype.card_fin,three] at u
    have sum := card_union_add_card_inter (neighbours R a) D
    have n := (high a a.property).trans (reach pair a)
    omega
  obtain ⟨g,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' B).mp hall
  let f := fun x => if h : x ∈ A then g ⟨x,h⟩ else x
  have atA (x) (hx : x ∈ A) : f x = g ⟨x,hx⟩ := dite_eq_left hx
  refine ⟨f,?_,?_⟩
  · intro x hx y hy e
    rw [atA x hx,atA y hy] at e
    exact congrArg Subtype.val (inj e)
  intro x hx
  rw [atA x hx]
  obtain ⟨a,b⟩ := mem_inter.mp (ok ⟨x,hx⟩)
  obtain ⟨d,e⟩ := mem_filter.mp b
  exact ⟨mem_compl.mp d,near.mp a,e⟩

end EFL13M33Three.Outside.Regular.Leaf
