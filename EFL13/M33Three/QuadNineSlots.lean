module
public import EFL13.M33Three.QuadNineChoose
@[expose] public section
namespace EFL13M33Three.QuadNine
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem slotsHall : ∀ a b c d : Fin 5, b ≤ a → c ≤ b → d ≤ c →
    11 ≤ a.val+b.val+c.val+d.val →
    ∀ x y z w : Bool,
    ask x (need a) + ask y (need b) + ask z (need c) + ask w (need d) ≤
      max (max (ask x (lo a)) (ask y (lo b)))
        (max (ask z (lo c)) (ask w (lo d))) := by
  decide +kernel

theorem tenNotEnough : ¬ (need 1 + need 1 ≤ max (lo 1) (lo 1)) := by decide
open Finset
variable {X : Type} [DecidableEq X]

theorem slotsChoose (r : Fin 4 → Fin 5) (O : Fin 4 → Finset X)
    (ab : r 1 ≤ r 0) (bc : r 2 ≤ r 1) (cd : r 3 ≤ r 2)
    (many : 11 ≤ (r 0).val+(r 1).val+(r 2).val+(r 3).val)
    (ha : lo (r 0) ≤ (O 0).card) (hb : lo (r 1) ≤ (O 1).card)
    (hc : lo (r 2) ≤ (O 2).card) (hd : lo (r 3) ≤ (O 3).card) :
    ∃ f : Ticket r → X, Function.Injective f ∧ ∀ t, f t ∈ O t.1 := by
  classical
  let opts : Ticket r → Finset X := fun t => O t.1
  apply (all_card_le_biUnion_card_iff_existsInjective' opts).mp
  intro S
  let seen (i : Fin 4) := decide (i ∈ S.image Sigma.fst)
  let W := S.biUnion opts
  have sub (i : Fin 4) (h : seen i = true) : O i ⊆ W := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (of_decide_eq_true h)
    exact subset_biUnion_of_mem opts ht
  have one (i : Fin 4) {n : ℕ} (h : n ≤ (O i).card) : ask (seen i) n ≤ W.card := by
    unfold ask
    split
    · exact h.trans (card_le_card (sub i ‹_›))
    · exact Nat.zero_le _
  have upper := ticketBound r S
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← Nat.add_assoc] at upper
  exact upper.trans ((slotsHall _ _ _ _ ab bc cd many (seen 0) (seen 1) (seen 2) (seen 3)).trans
    (max_le (max_le (one 0 ha) (one 1 hb)) (max_le (one 2 hc) (one 3 hd))))
end EFL13M33Three.QuadNine
