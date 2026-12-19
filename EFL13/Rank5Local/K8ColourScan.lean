module
public import EFL13.Rank5Local.K8Packing
@[expose] public section

namespace EFLK8ColourScan
open EFLK8Packing

def stamp (r : Record) := r.1 <<< (13*r.2.val)

def scan : List Record → Nat → Bool
  | [], _ => true
  | p :: ps, seen => seen &&& stamp p == 0 && scan ps (seen ||| stamp p)

private theorem facts (ps : List Record) (seen : Nat) (h : scan ps seen = true) :
    (∀ p ∈ ps, seen &&& stamp p = 0) ∧
    ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → stamp p &&& stamp q = 0 := by
  induction ps generalizing seen with
  | nil => simp
  | cons u us ih =>
    obtain ⟨clean,tail⟩ := Bool.and_eq_true_iff.mp h
    have hu := beq_iff_eq.mp clean
    obtain ⟨new,dis⟩ := ih _ tail
    have split (p : Record) (hp : p ∈ us) :
        seen &&& stamp p = 0 ∧ stamp u &&& stamp p = 0 := by
      simpa only [Nat.and_or_distrib_right,Nat.or_eq_zero_iff] using new p hp
    constructor
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · exact hu
      · exact (split _ h).1
    · intro p hp q hq ne
      rcases List.mem_cons.mp hp with rfl | hpt <;> rcases List.mem_cons.mp hq with rfl | hqt
      · exact (ne rfl).elim
      · exact (split _ hqt).2
      · rw [Nat.and_comm]; exact (split _ hpt).2
      · exact dis p hpt q hqt ne

theorem ok_of_scan (ps : List Record) (h : scan ps 0 = true) : ok ps = true := by
  apply List.all_eq_true.mpr
  intro p hp
  apply List.all_eq_true.mpr
  intro q hq
  by_cases eq : p.1 = q.1
  · simp [eq]
  by_cases c : p.2 = q.2
  · have d := (facts ps 0 h).2 p hp q hq (fun e => eq (congrArg Prod.fst e))
    simp only [stamp,c,← Nat.shiftLeft_and_distrib,Nat.shiftLeft_eq_zero_iff] at d
    simp [d]
  · simp [c]

/-- Least significant base-13 digit is the colour of the first line. -/
def colours : List Nat → Nat → List (Fin 13)
  | [],_ => []
  | _::ls,v => ⟨v%13,Nat.mod_lt _ (by decide)⟩ :: colours ls (v/13)

theorem length_colours (ls : List Nat) (v : Nat) : ls.length = (colours ls v).length := by
  induction ls generalizing v with
  | nil => rfl
  | cons l ls ih => simp only [colours,List.length_cons,← ih]

def accepts (ms : List Nat) (v : Nat) : Bool :=
  let ls := lines ms
  scan (ls.zip (colours ls v)) 0

theorem colorable (ms : List Nat) (v : Nat) (h : accepts ms v = true) :
    EFL13Completion.Colorable (family ms) :=
  sound _ _ (length_colours _ _) (ok_of_scan _ h)

end EFLK8ColourScan
