module
public import EFL13.M33Three.FiveRup
@[expose] public section

namespace EFL13M33Three.FiveRup.Tape
abbrev DB := Nat → Clause
def valid (v : Model) (d : DB) (n : Nat) := ∀ i, i < n → holds v (d i)
def extract (p i : Nat) : Clause :=
  let v := p >>> (256 * (i % 64))
  (v &&& (2^128 - 1), (v >>> 128) &&& (2^128 - 1))

-- One 32-bit word per reference. The last reference must close the conflict.
def read (D : DB) (limit : Nat) : Nat → Clause → Nat → Bool
  | 0,_,_ => false
  | fuel+1,c,t =>
    let j := (t >>> 9) &&& 8388607
    let pos := t &&& 1 == 1
    let i := (t >>> 1) &&& 255
    let rest := t >>> 32
    decide (j < limit) &&
      (if rest == 0 then closed c (D j)
       else step c (D j) i pos && read D limit fuel (push c i pos) rest)

variable {v : Model} {D : DB} {n : Nat}
theorem sound (h : valid v D n) (k : Nat) (c : Clause) (t : Nat)
    (ok : read D n k c t = true) : holds v c := by
  induction k generalizing c t with
  | zero => simp [read] at ok
  | succ k ih =>
    rw [read] at ok
    obtain ⟨le,proof⟩ := Bool.and_eq_true_iff.mp ok
    have old := h _ (of_decide_eq_true le)
    split at proof
    · exact done proof old
    obtain ⟨good,more⟩ := Bool.and_eq_true_iff.mp proof
    exact unit good old (ih _ _ more)

def block (d : DB) (fuel : Nat) : Nat → List Nat → Bool
  | _,[] => true
  | i,t::ts => read d i fuel (d i) t && block d fuel (i+1) ts

theorem extend (fuel : Nat) (ts : List Nat) (ok : block D fuel n ts = true)
    (h : valid v D n) : valid v D (n+ts.length) := by
  induction ts generalizing n with
  | nil => exact h
  | cons t ts ih =>
    rw [block,Bool.and_eq_true] at ok
    have next : valid v D (n+1) := by
      intro i hi
      by_cases lt : i < n
      · exact h i lt
      have eq : i = n := by omega
      subst i
      exact sound h _ _ _ ok.1
    rw [List.length_cons,show n + (ts.length+1) = n+1+ts.length by omega]
    exact ih ok.2 next

def first (d : DB) (n : Nat) := (List.range n).map d
theorem init (h : ∀ c ∈ first D n, holds v c) : valid v D n :=
  fun i hi => h _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

theorem finish {k : Nat} (last : D k = (0,0)) (h : valid v D (k+1)) : False :=
  empty (last ▸ h k (Nat.lt_succ_self k))
end EFL13M33Three.FiveRup.Tape
