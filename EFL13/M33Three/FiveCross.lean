module
public import EFL13.M33Three.FiveSelect
public import EFL13.M33Three.FiveSixPick

@[expose] public section
namespace EFL13M33Three.TriFive
open Tri345 FourRepair EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular FiveBoard
variable {Q H : Family} {T A B C : Line} {a b c k x y z : Fin 13} {g : Line → Fin 13}

variable {i j u v : Point}

def trim (S : Line) (x i y j w : Point) :=
  if w = x then S.erase i else if w = y then S.erase j else S

theorem trimSpec {l w : Point} {S : Line} (xy : x ≠ y) (bc : b ≠ c)
    (h : l ∈ trim S x i y j w) :
    l ∈ S ∧ compatible ⟨b,x,i⟩ ⟨c,w,l⟩ ∧ compatible ⟨b,y,j⟩ ⟨c,w,l⟩ := by
  unfold trim at h
  simp only [compatible]
  split_ifs at h
  · rw [mem_erase] at h; grind
  · rw [mem_erase] at h; grind
  · grind

theorem trimBound {t : Point → Nat} {w : Point} {S : Line}
    (xb : x ∈ B) (yb : y ∈ B)
    (s : 4 + mark A w + mark B w ≤ S.card + t w) (i j : Point) :
    4 + mark A w + (if w ∈ B ∧ w ≠ x ∧ w ≠ y then 1 else 0) ≤
      (trim S x i y j w).card + t w := by
  have le (r : Point) : S.card ≤ (S.erase r).card + 1 := by
    by_cases h : r ∈ S
    · rw [card_erase_of_mem h];omega
    simp [h]
  have := le i
  have := le j
  unfold trim
  unfold mark at *
  split_ifs at * <;> grind

theorem pickC {t : Point → Nat} {S : Point → Line}
    (nc : C.card = 6) (xb : x ∈ B) (yb : y ∈ B)
    (reserve : ∃ v ∈ C, t v ≤ 1 ∨ (t v ≤ 2 ∧ (v ∈ A ∨ v ∈ B ∧ v ≠ x ∧ v ≠ y)))
    (s : ∀ w ∈ C, 4 + mark A w + mark B w ≤ (S w).card + t w)
    (pair : ∀ x y, x ≠ y → t x + t y ≤ 5) (i j : Point) :
    ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧
      1 ≤ (trim (S u) x i y j u).card ∧ 3 ≤ (trim (S v) x i y j v).card := by
  obtain ⟨v,hv,r⟩ := reserve
  obtain ⟨u,hu,ne,le⟩ := sparsePick (B := C) (D := {v}) pair (by simp [nc])
  rw [mem_singleton] at ne
  have f := trimBound (t := t) xb yb (s u hu) i j
  have d := trimBound (t := t) xb yb (s v hv) i j
  refine ⟨u,hu,v,hv,ne,by omega,?_⟩
  rcases r with sm|⟨sm,h|h⟩
  · omega
  · rw [show mark A v = 1 by simp [mark,h]] at d;omega
  rw [ite_eq_left h] at d
  omega
end EFL13M33Three.TriFive
