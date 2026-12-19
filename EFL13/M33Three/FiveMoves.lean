module
public import EFL13.M33Three.Tri345Transfer
public import EFL13.M33Three.FiveShape

@[expose] public section
namespace EFL13M33Three.TriFive
open Tri345 FourRepair EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular FiveBoard
variable {Q H : Family} {T A B C : Line} {a b c k x y z : Fin 13} {g : Line → Fin 13}

structure Move where
  r : Point
  x : Point
  i : Point
  deriving DecidableEq

def Move.edge (m : Move) : Line := {m.r,m.x}
def compatible (m n : Move) :=
  (m.r ≠ n.r ∨ m.x ≠ n.x) ∧ (m.i ≠ n.i ∨ (m.r ≠ n.r ∧ m.x ≠ n.x))

def Ready (Q : Family) (T : Line) (g : Line → Point) (k b c : Point) (ms : List Move) :=
  ∀ m ∈ ms, (m.r = b ∨ m.r = c) ∧ m.x ∈ adj Q m.r ∧ m.i ∈ avail Q T m.r g k m.x

def rest (A : Line) (r : Point) (ms : List Move) :=
  A.filter fun x => ¬ ∃ m ∈ ms, m.r = r ∧ m.x = x

def drops (mate : Point → Point → Point) : List Move → Family
  | [] => ∅
  | m::ms =>
    if mate m.x m.i = m.x then drops mate ms else
      insert ({m.x,mate m.x m.i} : Line) (drops mate ms)

def debt (mate : Point → Point → Point) (x : Point) : List Move → Nat
  | [] => 0
  | m::ms => (if mate m.x m.i ≠ m.x ∧ mate m.x m.i = x then 1 else 0) + debt mate x ms

theorem mem_drop {mate : Point → Point → Point} {L : Line} {ms : List Move} :
    L ∈ drops mate ms ↔ ∃ m ∈ ms, mate m.x m.i ≠ m.x ∧ L = {m.x,mate m.x m.i} := by
  induction ms with
  | nil => simp [drops]
  | cons m ms ih =>
    rw [drops]
    split <;> rename_i h <;> simp [h,ih]

theorem drops_size (mate : Point → Point → Point) (ms : List Move) :
    (drops mate ms).card ≤ ms.length := by
  induction ms with
  | nil => simp [drops]
  | cons m ms ih =>
    rw [drops,List.length_cons]
    split
    · omega
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ih 1)

def starts (r : Point) (ms : List Move) := (ms.filter fun m => m.r == r).length

theorem rest_cons (A : Line) (r : Point) (m : Move) (ms : List Move) :
    rest A r (m::ms) = if m.r = r then (rest A r ms).erase m.x else rest A r ms := by
  ext x
  by_cases h : m.r = r <;> simp [rest,h]
  grind

theorem still {m : Move} {ms : List Move} (ok : (m::ms).Pairwise compatible)
    (hx : m.x ∈ A) : m.x ∈ rest A m.r ms := by
  refine mem_filter.mpr ⟨hx,?_⟩
  rintro ⟨n,hn,hr,hx'⟩
  exact ((List.pairwise_cons.mp ok).1 _ hn).1.elim (fun h => h hr.symm) (fun h => h hx'.symm)

theorem rest_size {ms : List Move} (r : Point) (ok : ms.Pairwise compatible)
    (ready : Ready Q T g k b c ms) : (rest (adj Q r) r ms).card + starts r ms = (adj Q r).card := by
  induction ms with
  | nil => simp [rest,starts]
  | cons m ms ih =>
    have step := ih (List.pairwise_cons.mp ok).2 (fun n h => ready n (List.mem_cons_of_mem _ h))
    rw [rest_cons]
    have hx := still ok (ready _ List.mem_cons_self).2.1
    unfold starts at *
    by_cases h : m.r = r
    · subst r
      simp only [beq_self_eq_true,List.filter_cons_of_pos,List.length_cons,ite_true]
      rw [card_erase_of_mem hx]
      have := card_pos.mpr ⟨_,hx⟩
      omega
    simp [h,step]
end EFL13M33Three.TriFive
