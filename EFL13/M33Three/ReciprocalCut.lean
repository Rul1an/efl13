module
public import EFL13.M33Three.ReciprocalForbid
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Forbid
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 3200000
def localCheck (roots exceptions : Rep) (v : ℕ) :=
  (gen [] 10 2 1023).all fun m =>
    !Stripe3.allowed roots m || exceptions.contains m || (m &&& v) != 0

theorem cut {x : ℕ} {roots exceptions : Rep} (V : Line) (small : V.card < x)
    (test : localCheck roots exceptions (mask V) = true) :
    Obstruction roots x exceptions := by
  classical
  constructor
  intro T R ls tr row sub sz
  by_contra! no
  have hits (M) (m : M ∈ R) : ∃ v ∈ V, v ∈ M := by
    have allow : Stripe3.allowed roots (mask M) = true := by
      rcases mem_union.mp (sub m) with t|t
      · have h3 := tr _ t
        have := row.size M m
        omega
      exact Stripe3.avoids ls (mem_filter.mp t).2
    have g := genTen (row.size M m) (row.inside M m) (Subset.rfl : firstTen ⊆ firstTen)
    rw [firstMask] at g
    have u := List.all_eq_true.mp test (mask M) g
    have nz : mask M &&& mask V ≠ 0 := by simpa [allow,no M m] using u
    by_contra! miss
    apply nz
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff]
    by_cases h : (mask V).testBit i = true
    · obtain ⟨v,hv,rfl⟩ := mem_map.mp ((testBit_mask V i).mp h)
      have neg : (mask M).testBit v.val = false := Bool.eq_false_iff.mpr (fun z => miss v hv ((bit_mask _ _).mp z))
      simp [neg]
    simp [Bool.eq_false_iff.mpr h]
  choose! f hv hm using hits
  have le : R.card ≤ V.card := card_le_card_of_injOn f (fun M m => hv M m) (by
    intro M m N n eq
    by_contra ne
    exact disjoint_left.mp (row.apart M m N n ne) (hm M m) (eq.symm ▸ hm N n))
  omega

def three : Line := {7,8,9}
theorem small : three.card < 4 := by decide +kernel
theorem cut0 : Entry [7,25,42,52,76,82,97] 4 4 4 :=
  empty (cut (exceptions := []) three small (by decide +kernel))
theorem cut1 : Entry [7,25,42,52,82,97,140] 4 4 4 :=
  double (cut (exceptions := [68,72]) three small (by decide +kernel))
end EFL13M33Three.QuadNine.Walk10.Forbid
