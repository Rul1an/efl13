module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeTransport
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeRows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows
open Finset LL
open EFL13Geometry (Family)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

namespace EflAux0300
theorem packed_lt (l : List Bool) : Bundles.scatter 1 l < 2 ^ l.length := by
  induction l with
  | nil => simp [Bundles.scatter]
  | cons a t ih =>
    rw [Bundles.scatter,List.length_cons,pow_one,pow_succ]
    split <;> omega

theorem packed_true {l : List Bool} {i : ℕ} (h : i < l.length)
    (b : (Bundles.scatter 1 l).testBit i = true ∨ l[i]? = some true) : l[i] = true := by
  rcases b with b|b
  · have eq := Bundles.rectangle (w:=1) (v:=1) (i:=0) (by decide) (by decide) h
    have bit : (1 : ℕ).testBit 0 = true := by decide
    simpa only [one_mul,Nat.add_zero,bit,Bool.and_true,b] using eq.symm
  simpa only [List.getElem?_eq_getElem h,Option.some.injEq] using b

end EflAux0300
open EflAux0300 (packed_lt packed_true)
def grid {roots : Rep} (tr : ∀ M ∈ base roots, M.card = 3)
    (P : Words (base roots)) (test : ℕ → Rep → Bool)
    (sound : ∀ k, k < P.width → ∀ h, h ≤ 3 → ∀ t ∈ rows roots h,
      test k t = true → P.accept k (base t)) : Grid P where
  width h := (rows roots h).length
  mask h k := Bundles.scatter 1 ((rows roots h).map (test k))
  flags h k := (rows roots h).map (test k)
  bounded h k _ _ := by
    have := packed_lt ((rows roots h).map (test k))
    rwa [List.length_map] at this
  length _ _ _ _ := List.length_map _
  found h le A valid := by
    obtain ⟨i,rfl⟩ := position tr valid.1 valid.2.1 valid.2.2
    refine ⟨i.val,i.isLt,?_⟩
    intro k hk bit
    have lt : i.val < ((rows roots h).map (test k)).length := by
      rw [List.length_map]
      exact i.isLt
    have val := packed_true lt bit
    rw [List.getElem_map] at val
    exact sound k hk h le _ (List.get_mem (rows roots h) i) val

theorem X3.normalizeField : ∀ a, 2 ≤ a → a ≤ 4 → ∀ A, Eligible (base X3.roots) a A →
    ∃ σ : Point ↪ Point, firstNine.map σ = firstNine ∧ send σ (base X3.roots) = base X3.roots ∧
      send σ A ∈ X3.first a := by
  intro a lo hi A h
  exact X3.normalized a lo hi A h.1 h.2.1 h.2.2

end EFL13M33Three.QuadNine.OddThree.OrbitRows
