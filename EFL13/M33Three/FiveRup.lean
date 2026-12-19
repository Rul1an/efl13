module

@[expose] public section
namespace EFL13M33Three.FiveRup

abbrev Clause := Nat × Nat
abbrev Model := Nat → Bool
def holds (v : Model) (c : Clause) : Prop :=
  (∃ i, c.1.testBit i = true ∧ v i = true) ∨ (∃ i, c.2.testBit i = true ∧ v i = false)

def sub (a b : Nat) := (a &&& b) == a
def closed (c d : Clause) := sub d.1 c.1 && sub d.2 c.2

-- c contains the literals already forced to be false by the contradiction assumption.
def step (c d : Clause) (i : Nat) (positive : Bool) :=
  if positive then sub d.1 (c.1 ||| 2^i) && sub d.2 c.2
  else sub d.1 c.1 && sub d.2 (c.2 ||| 2^i)
def push (c : Clause) (i : Nat) (positive : Bool) : Clause :=
  if positive then (c.1,c.2 ||| 2^i) else (c.1 ||| 2^i,c.2)

variable {v : Model} {c d : Clause}
theorem subset {a b i : Nat} (h : sub a b = true) (t : a.testBit i = true) :
    b.testBit i = true := by
  have e := congrArg (fun z : Nat => z.testBit i) (beq_iff_eq.mp h : a &&& b = a)
  simpa only [Nat.testBit_and,t,Bool.true_and] using e

theorem done (h : closed c d = true) (hd : holds v d) : holds v c := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
  rcases hd with ⟨i,t,u⟩|⟨i,t,u⟩
  · exact .inl ⟨i,subset l t,u⟩
  exact .inr ⟨i,subset r t,u⟩

theorem unit {i : Nat} {b : Bool} (h : step c d i b = true)
    (hd : holds v d) (hp : holds v (push c i b)) : holds v c := by
  cases b <;> simp only [step,push,Bool.false_eq_true,ite_false,ite_true,Bool.and_eq_true] at h hp
  · by_cases ei : v i = false
    · rcases hp with ⟨j,t,u⟩|⟨j,t,u⟩
      · simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at t
        rcases t with p|rfl
        · exact .inl ⟨j,p,u⟩
        simp [ei] at u
      exact .inr ⟨j,t,u⟩
    rcases hd with ⟨j,t,u⟩|⟨j,t,u⟩
    · exact .inl ⟨j,subset h.1 t,u⟩
    have e := subset h.2 t
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at e
    rcases e with p|rfl
    · exact .inr ⟨j,p,u⟩
    exact False.elim (ei u)
  by_cases ei : v i = true
  · rcases hp with ⟨j,t,u⟩|⟨j,t,u⟩
    · exact .inl ⟨j,t,u⟩
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at t
    rcases t with p|rfl
    · exact .inr ⟨j,p,u⟩
    simp [ei] at u
  rcases hd with ⟨j,t,u⟩|⟨j,t,u⟩
  · have e := subset h.1 t
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at e
    rcases e with p|rfl
    · exact .inl ⟨j,p,u⟩
    exact False.elim (ei u)
  exact .inr ⟨j,subset h.2 t,u⟩

theorem empty (h : holds v (0,0)) : False := by
  simp [holds] at h
end EFL13M33Three.FiveRup
