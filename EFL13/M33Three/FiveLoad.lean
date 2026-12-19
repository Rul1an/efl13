module
public import EFL13.M33Three.FiveSafe
public import EFL13.M33Three.FiveMoves

@[expose] public section
namespace EFL13M33Three.TriFive
open Tri345 FourRepair EFL13Geometry EFL13Completion Finset BKW NineSplit
open Outside Outside.Regular FiveBoard
variable {Q H : Family} {T A B C : Line} {a b c k x y z : Fin 13} {g : Line → Fin 13}

variable {ms : List Move}

def mark (A : Line) (x : Point) := if x ∈ A then 1 else 0
def load (A B C : Line) (x : Point) := mark A x + mark B x + mark C x

theorem as_load (A B C : Line) (x : Point) :
    FiveBoard.count (flags A B C x) = load A B C x := by
  simp [FiveBoard.count,flags,load,mark,Bool.toNat]

theorem mark_cons {m : Move} (ok : (m::ms).Pairwise compatible)
    (hx : m.x ∈ adj Q m.r) (r y : Point) :
    mark (rest (adj Q r) r (m::ms)) y + (if m.r = r ∧ m.x = y then 1 else 0) =
      mark (rest (adj Q r) r ms) y := by
  rw [rest_cons]
  by_cases e : m.r = r
  · subst r
    by_cases q : m.x = y
    · subst y
      simp [mark,still ok hx]
    simp [q,Ne.symm q,mark]
  simp [e]

def degD (H : Family) (y : Point) := (H.filter (fun L => y ∈ L)).card

theorem deg_insert (L : Line) (H : Family) (y : Point) :
    degD (insert L H) y ≤ degD H y + mark L y := by
  unfold degD mark
  rw [filter_insert]
  split
  · exact card_insert_le _ _
  exact le_rfl

theorem deg_step (mate : Point → Point → Point) (y : Point) (m : Move) (l : List Move) :
    degD (drops mate (m::l)) y ≤ degD (drops mate l) y +
      (if m.x = y then 1 else 0) + (if mate m.x m.i ≠ m.x ∧ mate m.x m.i = y then 1 else 0) := by
  rw [drops]
  split
  · omega
  have h := deg_insert ({m.x,mate m.x m.i} : Line) (drops mate l) y
  simp only [mark,mem_insert,mem_singleton] at h
  split_ifs at * <;> grind

theorem account (mate : Point → Point → Point) (y : Point)
    (ok : ms.Pairwise compatible) (ready : Ready Q T g k b c ms) :
    load A (rest (adj Q b) b ms) (rest (adj Q c) c ms) y + degD (drops mate ms) y ≤
    load A (adj Q b) (adj Q c) y + debt mate y ms := by
  induction ms with
  | nil => simp [rest,drops,degD,debt]
  | cons m l ih =>
    have prev := ih (List.pairwise_cons.mp ok).2 (fun n h => ready n (List.mem_cons_of_mem _ h))
    obtain ⟨alt,hx,_⟩ := ready m List.mem_cons_self
    have rb := mark_cons ok hx b y
    have rc := mark_cons ok hx c y
    have d := deg_step mate y m l
    rw [debt]
    unfold load at *
    rcases alt with e|e <;> by_cases q : m.x = y <;>
      simp only [e,q,not_false_eq_true,and_true,and_false,ite_true,ite_false] at * <;> omega
end EFL13M33Three.TriFive
