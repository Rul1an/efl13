module
public import EFL13.Rainbow8.Columns
@[expose] public section
namespace EFLRainbow8

abbrev Plane := Nat × Nat × Nat
abbrev Shade := Bool × Bool × Bool
def shade (p : Plane) (r : Nat) : Shade := (p.1.testBit r,p.2.1.testBit r,p.2.2.testBit r)
def difference (a b : Plane) :=
  (a.1 ^^^ b.1) ||| (a.2.1 ^^^ b.2.1) ||| (a.2.2 ^^^ b.2.2)
def apart (bits : Nat) (a b : Plane) := (bits &&& difference a b) == bits

theorem apart_sound {bits r} {a b : Plane} (valid : apart bits a b = true)
    (live : bits.testBit r = true) : shade a r ≠ shade b r := by
  intro eq
  have ha := congrArg Prod.fst eq
  have hb := congrArg (fun x : Shade => x.2.1) eq
  have hc := congrArg (fun x : Shade => x.2.2) eq
  change a.1.testBit r = b.1.testBit r at ha
  change a.2.1.testBit r = b.2.1.testBit r at hb
  change a.2.2.testBit r = b.2.2.testBit r at hc
  have h := congrArg (fun n : Nat => n.testBit r) (beq_iff_eq.mp valid)
  simp [difference,Nat.testBit_xor,ha,hb,hc,live] at h

/-- All distinct pairs in one matching, or the incident pairs across an edge list. -/
def constraints (es : List Nat) (p : Nat → Nat → Bool) : List (Nat × Nat) :=
  es.flatMap fun a => ((es.filter fun b => a < b && p a b).map fun b => (a,b))
theorem in_constraints {es : List Nat} {p : Nat → Nat → Bool} {a b : Nat}
    (ha : a ∈ es) (hb : b ∈ es) (lt : a < b) (h : p a b = true) : (a,b) ∈ constraints es p := by
  exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,by simp [lt,h]⟩,rfl⟩⟩

def good (table : Nat → Plane) (bits : Nat) (pairs : List (Nat × Nat)) :=
  pairs.all fun e => apart bits (table e.1) (table e.2)
theorem good_sound {table bits pairs r} (ok : good table bits pairs = true)
    (live : Nat.testBit bits r = true) {a b : Nat} (pair : (a,b) ∈ pairs) :
    shade (table a) r ≠ shade (table b) r :=
  apart_sound (List.all_eq_true.mp ok (a,b) pair) live
end EFLRainbow8
