module
public import EFL13.M33Three.NineDeck
@[expose] public section
namespace EFL13M33Three.Tri345
open EFL13Geometry EFL13Completion Finset BKW NineSplit

def clear (n w : Nat) := stripe n ^^^ (w >>> 3)
def anchor (n w : Nat) := clear n w &&& (stripe n ^^^ (w >>> 2))
def flag (n a b c : Nat) :=
  anchor n a ||| anchor n b ||| anchor n c ||| (clear n a &&& clear n b &&& clear n c)

def Accept (a b c : Nat) :=
  a < 4 ∨ b < 4 ∨ c < 4 ∨ (a ≠ 8 ∧ b ≠ 8 ∧ c ≠ 8)

theorem clearBit {n i : Nat} (hi : i < n) (w : Nat) (h : (clear n w).testBit (8*i) = true) :
    (atRow w i).testBit 3 = false := by
  simp only [clear,Nat.testBit_xor,lit hi,Nat.testBit_shiftRight] at h
  simp only [atRow,Nat.testBit_and,Nat.testBit_shiftRight]
  rw [Nat.add_comm (8*i)]
  cases e : w.testBit (3+8*i) <;> simp [e] at *

theorem smallBit {n i : Nat} (hi : i < n) (w : Nat)
    (low : atRow w i < 9) (h : (anchor n w).testBit (8*i) = true) : atRow w i < 4 := by
  unfold anchor at h
  rw [Nat.testBit_and] at h
  obtain ⟨cl,sm⟩ := Bool.and_eq_true_iff.mp h
  have no := clearBit hi w cl
  have two : (atRow w i).testBit 2 = false := by
    simp only [Nat.testBit_xor,lit hi,Nat.testBit_shiftRight] at sm
    simp only [atRow,Nat.testBit_and,Nat.testBit_shiftRight]
    rw [Nat.add_comm (8*i)]
    cases e : w.testBit (2+8*i) <;> simp [e] at *
  have test : ∀ a : Fin 9, a.val.testBit 3 = false → a.val.testBit 2 = false → a.val < 4 := by decide
  exact test ⟨_,low⟩ no two

theorem flag_ok {n i : Nat} (hi : i < n) {a b c : Nat}
    (la : atRow a i < 9) (lb : atRow b i < 9) (lc : atRow c i < 9)
    (h : (flag n a b c).testBit (8*i) = true) : Accept (atRow a i) (atRow b i) (atRow c i) := by
  have f (w) (d : (clear n w).testBit (8*i) = true) : atRow w i ≠ 8 := by
    intro e
    have := clearBit hi w d
    rw [e] at this
    contradiction
  simp only [flag,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at h
  rcases h with ((p|q)|r)|⟨⟨x,y⟩,z⟩
  · exact Or.inl (smallBit hi a la p)
  · exact Or.inr (Or.inl (smallBit hi b lb q))
  · exact Or.inr (Or.inr (Or.inl (smallBit hi c lc r)))
  exact Or.inr (Or.inr (Or.inr ⟨f _ x,f _ y,f _ z⟩))

theorem common_asym (n : Nat) (u v : Nat) (hit : n < (support u n).card + (support v n).card) :
    ∃ i < n, u.testBit (8*i) = true ∧ v.testBit (8*i) = true := by
  have le := card_le_card (union_subset (filter_subset (fun i => u.testBit (8*i) = true) (range n))
    (filter_subset (fun i => v.testBit (8*i) = true) (range n)))
  change (support u n ∪ support v n).card ≤ (range n).card at le
  rw [card_range] at le
  have := card_union_add_card_inter (support u n) (support v n)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (support u n ∩ support v n).card by omega)
  obtain ⟨x,y⟩ := mem_inter.mp hi
  exact ⟨i,mem_range.mp (mem_filter.mp x).1,(mem_filter.mp x).2,(mem_filter.mp y).2⟩
end EFL13M33Three.Tri345
