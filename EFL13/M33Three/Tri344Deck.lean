module
public import EFL13.M33Three.Tri345Vote
@[expose] public section
namespace EFL13M33Three.Tri344
open EFL13Geometry EFL13Completion Finset BKW NineSplit

def votes3 (n l : Nat) (xs : Deck) :=
  xs.all (fun r => let ys := following r xs
    ys.all (fun t => (following t ys).all (fun u =>
      decide (l ≤ ((good r.2 t.2 u.2 &&& stripe n) % 255)))))

def votes2 (n l : Nat) (xs : Deck) :=
  xs.all (fun r => (following r xs).all (fun t =>
    decide (l ≤ ((diff r.2 t.2 &&& stripe n) % 255))))

def Both (n : Nat) (d : Deck) := ∀ r t u x y,
    Three (d.drop 7) r t u → x ∈ d.drop 7 → y ∈ following x (d.drop 7) →
    ∃ i < n, Geometry d i ∧
      Rainbow i r t u ∧ atRow x.2 i ≠ atRow y.2 i

theorem both {n l m : Nat} {d : Deck}
    (bound : n < 255) (sum : n < l + m) (base : basis n d = true)
    (p : votes3 n l (d.drop 7) = true)
    (q : votes2 n m (d.drop 7) = true) : Both n d := by
  intro r t u x y h hx hy
  let a := good r.2 t.2 u.2
  let b := diff x.2 y.2
  have v3 : l ≤ (support a n).card := by
    rw [← pop _ _ bound]
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp p _ h.first) _ h.next) _ h.last)
  have v2 : m ≤ (support b n).card := by
    rw [← pop _ _ bound]
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp q _ hx) _ hy)
  obtain ⟨i,hi,ha,hb⟩ := Tri345.common_asym n a b (by omega)
  exact ⟨i,hi,geometry base i hi,
    rainbow (mem_filter.mpr ⟨mem_range.mpr hi,ha⟩ : i ∈ support (good r.2 t.2 u.2) n),
    diff_ne _ _ _ hb⟩
end EFL13M33Three.Tri344
