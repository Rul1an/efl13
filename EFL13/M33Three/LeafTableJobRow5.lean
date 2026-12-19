module
public import EFL13.M33Three.LeafTableSlimReduce
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}
namespace Job
variable {n k : ℕ} {S : Scheme n k} {D : Fin n → ℕ} {A : Fin n → Finset C} {E : Fin n → Fin n → Prop}

abbrev I5 := Fin 5
def quint {α : Type} (x y z u w : α) (a : I5) :=
  if a = 0 then x else if a = 1 then y else if a = 2 then z else if a = 3 then u else w

theorem index5 : ∀ a : I5, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by decide

theorem compare5 {G : I5 → I5 → Prop} {F : I5 → Finset C} (h : Local G F)
    (L : I5 → Finset I5) (sym : ∀ i j, adj L i j → adj L j i) (irr : ∀ i, ¬ adj L i i)
    (a : G 0 1 ↔ adj L 0 1) (b : G 0 2 ↔ adj L 0 2) (c : G 0 3 ↔ adj L 0 3)
    (d : G 1 2 ↔ adj L 1 2) (e : G 1 3 ↔ adj L 1 3) (f : G 2 3 ↔ adj L 2 3)
    (u : G 0 4 ↔ adj L 0 4) (v : G 1 4 ↔ adj L 1 4)
    (w : G 2 4 ↔ adj L 2 4) (z : G 3 4 ↔ adj L 3 4) :
    G = adj L := by
  have back (x y) (m : G x y ↔ adj L x y) : G y x ↔ adj L y x :=
    ⟨fun u => sym _ _ (m.mp (h.rev _ _ u)),fun v => h.rev _ _ (m.mpr (sym _ _ v))⟩
  have self (x) : G x x ↔ adj L x x := by simp [h.irr,irr]
  funext x y
  apply propext
  rcases index5 x with rfl|rfl|rfl|rfl|rfl <;> rcases index5 y with rfl|rfl|rfl|rfl|rfl <;>
    first | assumption | exact self _ | apply back; assumption

theorem absent5 {G : I5 → I5 → Prop} {F : I5 → Finset C} (h : Local G F)
    {x y : I5} (eq : (F x).card = 0) (n : x ≠ y) (m : ¬ G x y) : False := by
  obtain ⟨i,u,_⟩ := h.share x y n m
  rw [card_eq_zero.mp eq] at u
  exact notMem_empty _ u

theorem alone5 {G : I5 → I5 → Prop} {F : I5 → Finset C} (h : Local G F)
    (a b c d : I5) (n : (F a).card = 1) (ne : a ∉ ({b,c,d} : Finset I5))
    (sz : ({b,c,d} : Finset I5).card = 3) (ab : ¬ G a b) (ac : ¬ G a c) (ad : ¬ G a d) : False := by
  have := h.few a n _ ne (by
    intro x u
    simp only [mem_insert,mem_singleton] at u
    rcases u with rfl|rfl|rfl
    · exact ab
    · exact ac
    exact ad)
  omega

end Job
end Table
end EFL13M33Three.Outside.Regular.Leaf
