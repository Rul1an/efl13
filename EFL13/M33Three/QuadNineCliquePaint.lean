module
public import EFL13.M33Three.QuadNineCheck
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Family} {L : Line}
namespace Clique
open EFLMask
def Paintable (k : ℕ) (Q : Family) :=
  ∃ c : ↥Q → Fin k, ∀ M N : ↥Q, M ≠ N → (∃ x, x ∈ M.val ∧ x ∈ N.val) → c M ≠ c N
def ValidK {k : ℕ} (s : List Nat) (C : Fin k → List Nat) : Prop :=
  (∀ a ∈ s, a < 8192 ∧ ∃ i, a ∈ C i) ∧
  (∀ x y : Fin 13, x ≠ y →
    (∃ i, 2^x.val + 2^y.val ∈ C i) ∨ ∃ a ∈ s, a.testBit x.val ∧ a.testBit y.val) ∧
  (∀ i, ∀ x ∈ C i, ∀ y ∈ C i, x ≠ y → x &&& y = 0)

theorem exactK {k : ℕ} {s : List Nat} (C : Fin k → List Nat) (v : ValidK s C) :
    Paintable k (completion (base s)) := by
  have avail (L : ↥(completion (base s))) : ∃ i, mask L.val ∈ C i := by
    rcases L with ⟨L,h⟩
    change ∃ i, mask L ∈ C i
    rcases mem_union.mp h with old | new
    · obtain ⟨a,ma,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp old)
      rw [mask_decode (n:=13) (v.1 a ma).1]
      exact (v.1 a ma).2
    obtain ⟨two,no⟩ := mem_missing.mp new
    obtain ⟨x,y,d,rfl⟩ := card_eq_two.mp two
    rcases v.2.1 x y d with done|⟨a,m,hx,hy⟩
    · simpa [mask,d] using done
    have mem : decode 13 a ∈ base s := List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,m,rfl⟩)
    exact (no _ mem (insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,
      singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩)).elim
  choose c ok using avail
  refine ⟨c,?_⟩
  rintro L M ne ⟨x,hx,hy⟩ eq
  have m := ok M
  rw [← eq] at m
  have z := v.2.2 _ _ (ok L) _ m (fun e => ne (Subtype.ext (mask_injective e)))
  have a : (mask L.val).testBit x.val := (testBit_mask _ _).mpr (mem_map.mpr ⟨x,hx,rfl⟩)
  have b : (mask M.val).testBit x.val := (testBit_mask _ _).mpr (mem_map.mpr ⟨x,hy,rfl⟩)
  have absurd := congrArg (fun t : Nat => t.testBit x.val) z
  simp only [Nat.testBit_and,a,b,Nat.zero_testBit] at absurd
  exact Bool.false_ne_true absurd.symm


end Clique
end EFL13M33Three.QuadNine
