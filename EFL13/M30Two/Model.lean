module
public import EFL13.M30Two.Placement
public import EFL13.M30Two.Normal
@[expose] public section
namespace EFLM30Two.Model
open Finset EFL13Geometry EFLThreeFivesM25 EFL13Completion EFLRestColours EFLM30Two.Placement EFLMixedPairs EFLM34Overlap EFLM30Two.Reserve
def GraphOK (D : Family) := ∀ Q : Family, EFLLeeg15.Lineair Q → (∀ L ∈ Q, L.card ≤ 4) →
  count Q 4 = 2 → count Q 3 ≤ 20 → pairs Q = D → Colorable Q
def same (k j : List Nat) := decide (k.toFinset = j.toFinset)
theorem bound {es : List Nat} (rows : List (List Nat)) (ok : ∀ k ∈ rows, Sol k)
    (check : (available es).all (fun k => rows.any (same k)) = true) : GraphOK (rawFamily es) := by
  intro Q g cap two few eq
  obtain ⟨k,hk,sk⟩ := complete g cap eq two
  obtain ⟨j,hj,good⟩ := List.any_eq_true.mp (List.all_eq_true.mp check _ hk)
  have ss : k.toFinset = j.toFinset := of_decide_eq_true good
  have families : rawFamily k = rawFamily j := by
    ext L
    simp only [EFLM30Two.mem_raw]
    simp only [← List.mem_toFinset,ss]
  exact ok j hj Q g (sk.trans families) few

theorem plain (es : List Edge) (ok : peelOK (fun x => (12-deg (family es) x)/2) ∅ es = true) :
    GraphOK (family es) := by
  intro Q g cap two few eq
  apply EFLM30Two.bulk_plan g few _ eq
  · simpa only [eq] using ok
  · have h : Q.filter (4 ≤ ·.card) = Q.filter (·.card=4) := by
      ext L
      simp only [mem_filter]
      exact ⟨fun ⟨l,h⟩ => ⟨l,le_antisymm (cap _ l) h⟩,fun ⟨l,h⟩ => ⟨l,h.ge⟩⟩
    rw [h];change count Q 4 ≤ 3;omega
end EFLM30Two.Model
