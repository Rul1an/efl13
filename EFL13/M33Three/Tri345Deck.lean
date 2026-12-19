module
public import EFL13.M33Three.Tri345Vote
@[expose] public section
namespace EFL13M33Three.Tri345
open EFL13Geometry EFL13Completion Finset BKW NineSplit

def votes3 (n l : Nat) (xs : Deck) :=
  xs.all (fun r => let ys := following r xs
    ys.all (fun t => (following t ys).all (fun u =>
      decide (l ≤ ((good r.2 t.2 u.2 &&& flag n r.2 t.2 u.2 &&& stripe n) % 255)))))

def votes2 (n l : Nat) (xs : Deck) :=
  xs.all (fun r => (following r xs).all (fun t =>
    decide (l ≤ ((diff r.2 t.2 &&& flag n r.2 t.2 t.2 &&& stripe n) % 255))))

def anchors (n : Nat) (d : Deck) :=
  d.all (fun r => !r.1.testBit 10 || (List.range n).all (fun i => decide (atRow r.2 i < 4)))

def Both (n : Nat) (d : Deck) := ∀ r t u x y,
    Three (d.drop 7) r t u → x ∈ d.drop 7 → y ∈ following x (d.drop 7) →
    ∃ i < n, Geometry d i ∧ (∀ r ∈ d, r.1.testBit 10 = true → atRow r.2 i < 4) ∧
      Rainbow i r t u ∧ atRow x.2 i ≠ atRow y.2 i ∧
      Accept (atRow r.2 i) (atRow t.2 i) (atRow u.2 i) ∧
      Accept (atRow x.2 i) (atRow y.2 i) (atRow y.2 i)

theorem both {n l m : Nat} {d : Deck}
    (bound : n < 255) (sum : n < l + m) (base : basis n d = true)
    (small : anchors n d = true) (p : votes3 n l (d.drop 7) = true)
    (q : votes2 n m (d.drop 7) = true) : Both n d := by
  intro r t u x y h hx hy
  let a := good r.2 t.2 u.2 &&& flag n r.2 t.2 u.2
  let b := diff x.2 y.2 &&& flag n x.2 y.2 y.2
  have v3 : l ≤ (support a n).card := by
    rw [← pop _ _ bound]
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp p _ h.first) _ h.next) _ h.last)
  have v2 : m ≤ (support b n).card := by
    rw [← pop _ _ bound]
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp q _ hx) _ hy)
  obtain ⟨i,hi,ha,hb⟩ := common_asym n a b (by omega)
  have geo := geometry base i hi
  have low (z : Col) (hz : z ∈ d.drop 7) := geo.1 _ (List.mem_of_mem_drop hz)
  have lr := low r h.first
  have lt := low t (List.mem_filter.mp h.next).1
  have lu := low u (List.mem_filter.mp (List.mem_filter.mp h.last).1).1
  have lx := low x hx
  have ly := low y (List.mem_filter.mp hy).1
  simp only [a,b,Nat.testBit_and,Bool.and_eq_true] at ha hb
  refine ⟨i,hi,geo,?_,rainbow (mem_filter.mpr ⟨mem_range.mpr hi,ha.1⟩ : i ∈ support (good r.2 t.2 u.2) n),
    diff_ne _ _ _ hb.1,flag_ok hi lr lt lu ha.2,flag_ok hi lx ly ly hb.2⟩
  intro z hz has
  have e := List.all_eq_true.mp small _ hz
  simp only [has,Bool.not_true,Bool.false_or] at e
  exact of_decide_eq_true (List.all_eq_true.mp e _ (List.mem_range.mpr hi))
end EFL13M33Three.Tri345
