module
public import EFL13.M33Three.LeafTableGrid
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

def must (x y : I4) := x ≠ y ∧ (x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1)
instance : DecidableRel must := fun _ _ => by unfold must; infer_instance

theorem gridMask (a b e f : C) (x y : I4) : gridB a b e f x y ≠ none ↔ must x y := by
  rcases index4 x with rfl|rfl|rfl|rfl <;> rcases index4 y with rfl|rfl|rfl|rfl <;>
    simp [gridB,quad,must]

theorem gridSymm (a b e f : C) (x y : I4) : gridB a b e f x y = gridB a b e f y x := by
  rcases index4 x with rfl|rfl|rfl|rfl <;> rcases index4 y with rfl|rfl|rfl|rfl <;> rfl

theorem gridProper (a b e f : C) (ab : a ≠ b) (ef : e ≠ f) (ae : a ≠ e)
    (bf : b ≠ f) (a4 : a ≠ 4) (b4 : b ≠ 4) (e4 : e ≠ 4) (f4 : f ≠ 4)
    (x y z : I4) (i : C) (m : gridB a b e f x y = some i) (n : gridB a b e f x z = some i) :
    y = z := by
  rcases index4 x with rfl|rfl|rfl|rfl <;> rcases index4 y with rfl|rfl|rfl|rfl <;>
    rcases index4 z with rfl|rfl|rfl|rfl <;> first | rfl | simp [gridB,quad] at m n
  all_goals grind

theorem gridGap : ∀ x y z : I4, x ≠ y → x ≠ z → ¬ must x y → ¬ must x z → y = z := by decide

theorem gridPay {a b e f : C} (ma : a ∈ pale) (mb : b ∈ pale) (me : e ∈ pale) (mf : f ∈ pale)
    (ae : a ≠ e) (bf : b ≠ f) (x : I4) :
    5 ≤ 2 * quad 0 0 2 2 x + (assigned (gridB a b e f) x).card + (gridW a b e f x).card := by
  have eq : assigned (gridB a b e f) x = univ.filter (must x) := by
    ext y
    simp [assigned,gridMask]
  rw [eq]
  have first : ((pale.erase a).erase e).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ae.symm,me⟩),card_erase_of_mem ma]
    decide
  have second : ((pale.erase b).erase f).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨bf.symm,mf⟩),card_erase_of_mem mb]
    decide
  rcases index4 x with rfl|rfl|rfl|rfl <;> simp [gridW,quad,first,second] <;> decide

theorem gridTwice (a b e f i : C) :
    (univ.filter fun x => i ∈ gridW a b e f x).card ≤ 2 := by
  apply le_trans _ (show ({0,1} : Finset I4).card ≤ 2 by decide)
  apply card_le_card
  intro x h
  rcases index4 x with rfl|rfl|rfl|rfl <;> simp [gridW,quad] at h ⊢

end Table
end EFL13M33Three.Outside.Regular.Leaf
