module
public import EFL13.M33Three.LeafSharpFollow
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Sharp
open EFLF3 EFL13M33Three.Outside.ShortPure
variable {S : Family} {p q : P} {U : Line}

structure Plate (Q : Family) (L : Line) : Prop where
  size : L.card = 4
  shape : ∃ a b u v : P, L = {a,b,u,v} ∧ degree Q a = 2 ∧ degree Q b = 2 ∧
    degree Q u = 3 ∧ (degree Q v = 3 ∧ 6 ≤ (high Q).card ∨ degree Q v = 4)

def options (Q : Family) (c : Line → C) (p x : P) :=
  (used (tri Q) c p ∪ used (tri Q) c x)ᶜ

theorem quota (one : degree Q p = 1) (c : Line → C) (x : P) :
    5 ≤ (options Q c p x).card + degree Q x := by
  have b (z) : (used (tri Q) c z).card ≤ degree Q z := card_image_le
  have := (card_union_le _ _).trans (Nat.add_le_add (b p) (b x))
  rw [options,card_compl,Fintype.card_fin]
  omega

theorem Plate.hall (s : Plate Q L) (one : degree Q p = 1)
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

end Sharp
end EFL13M33Three.Outside.Regular.Leaf
