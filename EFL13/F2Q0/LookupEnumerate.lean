module
public import EFL13.F2Q0.LookupWitness
@[expose] public section

namespace EFLF2Q0

abbrev LookupEntry := Nat × Nat
abbrev LookupTriple := Nat × Nat × Nat

def lookupRecord (m : Nat) : LookupEntry := (m, lookupAdd m)

/-- The generator and checker agree on the ordered list of admissible triples within a shard. -/
def lookupCompletions (d : LookupEntry) (opts first : List LookupEntry) : List LookupTriple :=
  first.flatMap (fun a =>
    opts.flatMap fun b =>
      if a.1 < b.1 ∧ a.1 &&& b.1 = 0 then
        let occupied := d.1 ||| a.1 ||| b.1
        let need := d.2 ||| a.2 ||| b.2
        opts.filterMap (fun c =>
          if b.1 < c.1 ∧ (a.1 ||| b.1) &&& c.1 = 0 ∧
              (need ||| c.2) &&& (65535 ^^^ (occupied ||| c.1)) = 0 then
            some (a.1,b.1,c.1)
          else none)
      else [])

def lookupZip (k : Nat) : List LookupTriple → List Nat → Bool
  | [], [] => true
  | (a,b,c) :: xs, w :: ws => lookupWitnessOK k a b c w && lookupZip k xs ws
  | _, _ => false

theorem lookupZip_mem {k : Nat} {xs : List LookupTriple} {ws : List Nat}
    (h : lookupZip k xs ws = true) {a b c : Nat} (inside : (a,b,c) ∈ xs) :
    LookupResult k a b c := by
  induction xs generalizing ws with
  | nil => simp at inside
  | cons x xs ih =>
    rcases x with ⟨i,j,l⟩
    cases ws with
    | nil => simp [lookupZip] at h
    | cons w ws =>
      obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp inside with e | rest
      · exact (congrArg (fun p : LookupTriple => LookupResult k p.1 p.2.1 p.2.2) e).mpr
          (lookupWitness_sound h0)
      · exact ih h1 rest

private theorem eq_zero_bit {m i : Nat} (h : m = 0) : m.testBit i = false := by simp [h]

private theorem disjointOr {a b c : Nat} (ac : a &&& c = 0) (bc : b &&& c = 0) :
    (a ||| b) &&& c = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have a0 := eq_zero_bit (i := i) ac
  have b0 := eq_zero_bit (i := i) bc
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit] at *
  cases hA : a.testBit i <;> cases hB : b.testBit i <;> cases hC : c.testBit i <;>
    simp_all

theorem lookupCompletion_mem {k a b c : Nat} {opts first : List LookupEntry}
    (a0 : lookupRecord a ∈ first) (b0 : lookupRecord b ∈ opts) (c0 : lookupRecord c ∈ opts)
    (ab : a < b) (bc : b < c) (dab : a &&& b = 0) (dac : a &&& c = 0) (dbc : b &&& c = 0)
    (sat : lookupSaturated k a b c = true) :
    (a,b,c) ∈ lookupCompletions (lookupRecord (lookupDiag k)) opts first := by
  apply List.mem_flatMap.mpr
  refine ⟨lookupRecord a,a0,List.mem_flatMap.mpr ⟨lookupRecord b,b0,?_⟩⟩
  have ba : (lookupRecord a).1 < (lookupRecord b).1 ∧
      (lookupRecord a).1 &&& (lookupRecord b).1 = 0 := ⟨ab,dab⟩
  rw [ite_eq_left ba]
  refine List.mem_filterMap.mpr ⟨lookupRecord c,c0,?_⟩
  dsimp only [lookupRecord]
  exact ite_eq_left ⟨bc,disjointOr dac dbc,beq_iff_eq.mp sat⟩

end EFLF2Q0
