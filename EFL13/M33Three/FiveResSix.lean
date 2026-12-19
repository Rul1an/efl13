module
public import EFL13.M33Three.FiveResRows

@[expose] public section
namespace EFL13M33Three.Vacancy.Res
open Finset EFLOuter8 EFLMask

abbrev bitAux (R : Rows) := atom (together R)

def endsAt (v w i : Nat) (x y : Block) : Prop :=
  (digit v i = x ∧ digit w i = y) ∨ (digit v i = y ∧ digit w i = x)

variable {v w i : Nat} {R : Rows} {x y : Block}
theorem endsAt.move (h : endsAt v w i x y) : bitAux R v w i ↔ together R x y := by
  unfold bitAux atom
  rcases h with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  · constructor <;> rintro ⟨r,j,k⟩ <;> exact ⟨r,k,j⟩

theorem transitive {B} (H : Bad B R) (v w p n i j k a b c : Nat)
    (test : n.testBit i ∧ n.testBit j ∧ p.testBit k ∧
      endsAt v w i (decode 8 a) (decode 8 b) ∧ endsAt v w j (decode 8 a) (decode 8 c) ∧
      endsAt v w k (decode 8 b) (decode 8 c)) : Clause (bitAux R v w) p n := by
  intro off on
  obtain ⟨l,m,r,xy,xz,yz⟩ := test
  exact off _ r (yz.move.mpr (H.legal.join (xy.move.mp (on _ l)) (xz.move.mp (on _ m))))

def incompatible (v w i j : Nat) : Prop :=
  ∃ x ∈ [digit v i,digit w i], ∃ y ∈ [digit v j,digit w j], x ≠ y ∧ ¬ Disjoint x y

theorem six {B} (H : Bad B R) (v w n : Nat) (idx : Fin 6 → Nat)
    (test : (∀ i, n.testBit (idx i)) ∧ ∀ i j, i ≠ j → incompatible v w (idx i) (idx j)) :
    Clause (bitAux R v w) 0 n := by
  intro _ on
  have hits (i : Fin 6) : ∃ t, digit v (idx i) ∈ R t ∧ digit w (idx i) ∈ R t :=
    on _ (test.1 i)
  choose t ht using hits
  have member (i : Fin 6) (b) (h : b ∈ [digit v (idx i),digit w (idx i)]) : b ∈ R (t i) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact (ht i).1
    exact (ht i).2
  have inj : Function.Injective t := by
    intro i j eq
    by_contra ne
    obtain ⟨a,ma,b,mb,diff,hit⟩ := test.2 i j ne
    exact hit (H.legal.matching (t j) a (eq ▸ member i a ma) b (member j b mb) diff)
  have := Fintype.card_le_of_injective t inj
  simp at this

end EFL13M33Three.Vacancy.Res
