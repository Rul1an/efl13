module
public import EFL13.BKWKernel
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

/-!
# Shared definitions

Edges of a bipartite graph are pairs `(a, b) : α × β`. A ranking is a pair of keys
`p q : α × β → ℕ`: `p` orders the edges at their left endpoint, `q` at their right endpoint.
-/

namespace BKW

variable {α β κ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq κ]

def degL (E : Finset (α × β)) (a : α) : ℕ := (E.filter (fun e => e.1 = a)).card
def degR (E : Finset (α × β)) (b : β) : ℕ := (E.filter (fun e => e.2 = b)).card

/-- Arc `e → f` of the oriented line graph: `f` shares an endpoint with `e` and ranks higher there. -/
def arc (p q : α × β → ℕ) (e f : α × β) : Prop :=
  (e.1 = f.1 ∧ p e < p f) ∨ (e.2 = f.2 ∧ q e < q f)

instance (p q : α × β → ℕ) : DecidableRel (arc p q) := fun _ _ => by
  unfold arc; infer_instance

/-- The keys are injective on the edges of `E` at every vertex. -/
def RankInj (E : Finset (α × β)) (p q : α × β → ℕ) : Prop :=
  (∀ e ∈ E, ∀ f ∈ E, e.1 = f.1 → p e = p f → e = f) ∧
    (∀ e ∈ E, ∀ f ∈ E, e.2 = f.2 → q e = q f → e = f)

/-- Number of edges of `E` ranked above `e` at its two endpoints (out-degree of `e`). -/
def outdeg (E : Finset (α × β)) (p q : α × β → ℕ) (e : α × β) : ℕ :=
  (E.filter (fun f => f.1 = e.1 ∧ p e < p f)).card + (E.filter (fun f => f.2 = e.2 ∧ q e < q f)).card

end BKW
