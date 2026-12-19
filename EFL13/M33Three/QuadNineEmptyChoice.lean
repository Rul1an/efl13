module
public import EFL13.M33Three.QuadNineEmptyTwo
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}

namespace Empty
abbrev Choices := Point → Finset Shade
abbrev Tables := Point → Board
def Ready (L : Line) (k : Point → ℕ) (I : Choices) (X : Tables) (z : Point) :=
  ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ (∀ t ∈ L, t ≠ a → t ≠ b → 3 ≤ k t) ∧
  ∃ i ∈ I a, ∃ j ∈ I b, i ≠ j ∧ ∃ D ⊆ X a, ∃ G ⊆ X b, Disjoint D G ∧
    (∀ w ∈ D, w.1 ≠ z ∧ w.2 ≠ i) ∧ (∀ w ∈ G, w.1 ≠ z ∧ w.2 ≠ j) ∧
    5 ≤ D.card + 2*k a ∧ 5 ≤ G.card + 2*k b

def diag (F : Family) (L : Line) (p : Lab) (u : Shade) (a : Point) :=
  cells p (free (outside L) p u (pairsAt F L a))

variable {p : Lab} {u : Shade} {a z : Point} {D : Board} {i : Shade}
theorem fixed {w : Cell} (m : w ∈ diag F L p u a) : w.2 = p w.1 := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp m
  rfl

theorem inject (lab : Set.InjOn p (↑(outside L) : Set Point)) (a : Point) :
    Set.InjOn Prod.snd (↑(diag F L p u a) : Set Cell) :=
  cells_shades lab (fun _ m => (mem_sdiff.mp (mem_filter.mp m).1).1)

theorem slots (S : Quad F L) (lab : Set.InjOn p (↑(outside L) : Set Point))
    (ha : a ∈ L) : 8 ≤ (diag F L p u a).card + 3*r F L a := by
  have cap := (S.matching ha).capacity S.nine lab u
  unfold diag
  rw [cells_card]
  rw [S.pairCount] at cap
  unfold lo at cap
  omega

theorem injectAdd {α : Type} {f : Cell → α}
    (inj : Set.InjOn f (↑D : Set Cell)) (v : Cell) (off : ∀ w ∈ D, f w ≠ f v) :
    Set.InjOn f (↑(insert v D) : Set Cell) := by
  intro x hx y hy eq
  rcases mem_insert.mp hx with rfl|h <;> rcases mem_insert.mp hy with rfl|k
  · rfl
  · exact (off _ k eq.symm).elim
  · exact (off _ h eq).elim
  · exact inj h k eq

structure GoodAt (F : Family) (L : Line) (c : Line → Fin 13) (a : Point) (B : Board) : Prop where
  valid : ∀ w ∈ B, (a,w.1) ∈ E F L ∧ low w.2 ∉ cols F L c a ∪ cols F L c w.1
  points : Set.InjOn Prod.fst (↑B : Set Cell)
  shades : Set.InjOn Prod.snd (↑B : Set Cell)
  quota : 6 ≤ 2*r F L a + B.card

theorem addOne (S : Quad F L) (lab : Set.InjOn p (↑(outside L) : Set Point))
    (hz : z ∈ hidden F L) {H : Line → Fin 4} (ha : a ∈ L)
    (hi : i ∈ freeLow F L (combined F L p u H) a z)
    (sub : D ⊆ diag F L p u a) (off : ∀ w ∈ D, w.1 ≠ z ∧ w.2 ≠ i)
    (quota : 5 ≤ D.card + 2*r F L a) :
    GoodAt F L (combined F L p u H) a (insert (z,i) D) := by
  refine ⟨?_,injectAdd ((cells_points _ _).mono sub) _ (fun w h => (off w h).1),
    injectAdd ((inject lab a).mono sub) _ (fun w h => (off w h).2),?_⟩
  · intro w hw
    rcases mem_insert.mp hw with rfl|m
    · exact ⟨S.spoke ha (mem_filter.mp hz).1 (hidden_off hz),(mem_filter.mp hi).2⟩
    exact S.spareCell H lab ha (sub m)
  · have no : (z,i) ∉ D := fun h => (off _ h).1 rfl
    rw [card_insert_of_notMem no]
    omega

end Empty
end EFL13M33Three.QuadNine
