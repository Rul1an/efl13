module
public import EFL13.M33Three.Tri344Deck
@[expose] public section
namespace EFL13M33Three.TriFive
open NineSplit Tri344 Finset

def Joint8 (n : Nat) (d : Deck) :=
  (∀ r t u, Three (d.drop 8) r t u →
    ∃ i < n, Geometry d i ∧ Rainbow i r t u) ∧
  (∀ a b x y, a ∈ d.drop 8 → b ∈ following a (d.drop 8) →
    x ∈ d.drop 8 → y ∈ following x (d.drop 8) →
    ∃ i < n, Geometry d i ∧ atRow a.2 i ≠ atRow b.2 i ∧ atRow x.2 i ≠ atRow y.2 i)

theorem joint8 {n : Nat} {d : Deck} (bound : n < 255) (base : basis n d = true)
    (p : votes3 n 1 (d.drop 8) = true)
    (q : votes2 n (n / 2 + 1) (d.drop 8) = true) : Joint8 n d := by
  constructor
  · intro r t u h
    have pos : 1 ≤ (support (good r.2 t.2 u.2) n).card := by
      rw [← pop _ _ bound]
      exact of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp (List.all_eq_true.mp p _ h.first) _ h.next) _ h.last)
    obtain ⟨i,hi⟩ := card_pos.mp pos
    have lt := mem_range.mp (mem_filter.mp hi).1
    exact ⟨i,lt,geometry base i lt,rainbow hi⟩
  intro a b x y ha hb hx hy
  have large (r t) (h : r ∈ d.drop 8) (v : t ∈ following r (d.drop 8)) :
      n / 2 + 1 ≤ (support (diff r.2 t.2) n).card := by
    rw [← pop _ _ bound]
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp q _ h) _ v)
  have := large _ _ ha hb
  have := large _ _ hx hy
  obtain ⟨i,hi,l,r⟩ := Tri345.common_asym n (diff a.2 b.2) (diff x.2 y.2) (by omega)
  exact ⟨i,hi,geometry base i hi,diff_ne _ _ _ l,diff_ne _ _ _ r⟩
end EFL13M33Three.TriFive
