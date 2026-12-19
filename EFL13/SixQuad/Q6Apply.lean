module
public import EFL13.SixQuad.NormaalQ
@[expose] public section

namespace EFLQ6
open Finset EFLLeeg15

def Coverage : Prop :=
  ∀ k ≤ 6, ∀ T : Finset Line, Form k T →
    ∃ e : Equiv.Perm P, ∃ c : EFLSK.Cert, c.StarCheck ∧
      (sk (base k) ∪ T).map (lineEmb e) = c.lines

theorem type16_from_coverage (cover : Coverage) (Q : Finset Line) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (cap : ∀ L ∈ Q, L.card ≤ 5)
    (five : (Q.filter (fun L => L.card = 5)).card = 1)
    (six : (Q.filter (fun L => L.card = 4)).card = 6) : EFLF3.Degenerate 12 Q := by
  apply normalized_star cover Q size linear
  have eq_filter (n : Nat) (hn : 4 ≤ n) :
      ((Q.filter (fun L => 4 ≤ L.card)).filter (fun L => L.card = n)) =
        Q.filter (fun L => L.card = n) := by
    ext L
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rw [h.2]; exact hn⟩, h.2⟩⟩
  refine ⟨?_, ?_, by rw [eq_filter 5 (by omega)]; exact five,
    by rw [eq_filter 4 (by omega)]; exact six⟩
  · intro L hL
    obtain ⟨hL, low⟩ := mem_filter.mp hL
    have := cap L hL
    omega
  · intro L hL M hM hLM
    exact linear L (mem_filter.mp hL).1 M (mem_filter.mp hM).1 hLM

end EFLQ6
