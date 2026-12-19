module
public import EFL13.M31FiveCensus.All
public import EFL13.Submission76TwentyTwo
@[expose] public section
namespace EFLM31Five
open Finset EFL13Geometry EFL13Completion
theorem eleven_pairs_five (Q : Family) (g : EFLLeeg15.Lineair Q) (cap : ∀ M ∈ Q, M.card ≤ 5)
    (pairs : count Q 2 = 11) (few : count Q 3 ≤ 22) (q0 : count Q 4 = 0) (f1 : count Q 5 = 1) :
    Colorable Q := by
  obtain ⟨U,uu⟩ := card_eq_one.mp f1
  have uf : U ∈ Q.filter (·.card = 5) := uu ▸ mem_singleton_self U
  obtain ⟨u,five⟩ := mem_filter.mp uf
  apply profile EFLM31FiveCases.all Q g u five _ few pairs
  intro M m ne
  have hi := cap M m
  have no4 : M.card ≠ 4 := fun e => by
    have pos : 0 < count Q 4 := card_pos.mpr ⟨M,mem_filter.mpr ⟨m,e⟩⟩
    omega
  have no5 : M.card ≠ 5 := fun e => ne (mem_singleton.mp (uu ▸ (mem_filter.mpr ⟨m,e⟩ : M ∈ Q.filter (·.card = 5))))
  omega
end EFLM31Five
namespace EFLNextDec10
open Finset EFL13Geometry EFL13Completion
def afterFive31 := after36.erase (31,11,19,0,1)
def PendingFive31 (Q : Family) := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ afterFive31
theorem count75 : afterFive31.length = 75 ∧ afterFive31.Nodup ∧
    (afterFive31.filter (fun t => t.2.2.2.2 = 1)).length = 24 := by decide +kernel
theorem reduceFive31 (Q : Family) (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q) (cov : Covers Q)
    (cap : ∀ M ∈ Q, M.card ≤ 5) (m : PendingAfter36 Q) : Colorable Q ∨ PendingFive31 Q := by
  let row := (Q.card,count Q 2,count Q 3,count Q 4,count Q 5)
  by_cases eq : row = (31,11,19,0,1)
  · have eq' := eq
    simp only [row,Prod.mk.injEq] at eq'
    exact .inl (EFLM31Five.eleven_pairs_five Q ⟨sz,lin,cov⟩ cap eq'.2.1 (by have := eq'.2.2.1;omega) eq'.2.2.2.1 eq'.2.2.2.2)
  · exact .inr ((List.mem_erase_of_ne eq).mpr m)
end EFLNextDec10
namespace Erdos19
open Finset EFL13Geometry EFL13Completion EFLNextDec10
theorem thirteen_after_five31
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingFive31 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_after_m36
  intro Q sz lin cov cap mem a b small one nr
  rcases reduceFive31 Q sz lin cov cap mem with yes | rest
  · exact yes
  · exact remaining Q sz lin cov cap rest a b small one nr

theorem thirteen_after_five31_with_keys (low : ∀ n ∈ EFLOuter8Keys.rest, EFLOuter8Keys.KeyOK n)
    (remaining : ∀ Q : Family, (∀ a∈Q, 2≤a.card) → Linear Q → Covers Q →
      (∀ a∈Q, a.card≤5) → PendingFive31 Q → ¬ additionalShortCase Q → ¬ closedExtra Q →
      ¬ smallPairProjection Q → ¬ oneUnusedPairProjection Q → ¬ nonRest5 Q → ¬ lowFive Q → Colorable Q) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply thirteen_with_twenty_two_low_spaces low
  intro Q sz lin cov cap mem a b small one nr ll
  rcases reduceFive31 Q sz lin cov cap mem with yes | rest
  · exact yes
  · exact remaining Q sz lin cov cap rest a b small one nr ll
end Erdos19
