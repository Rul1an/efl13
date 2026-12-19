module
public import EFL13.Rank5Local.K8ColourScan
@[expose] public section

namespace EFLK8ColourFast
open EFLK8Packing EFLK8ColourScan

abbrev Edge := (Nat × Nat) × Nat
def support (x : Nat) : List Edge → Nat
  | [] => 0
  | e :: es => (if e.1.1 == x || e.1.2 == x then 2^e.2 else 0) ||| support x es

def incident : Array Nat := #[127,8065,254082,3940612,29639176,105415696,177276960,220336192]
theorem table_ok : ∀ x : Fin 8, incident[x.val]! = support x edges.zipIdx := by decide +kernel

private theorem bit_zero (w j : Nat) : w &&& 2^j = 0 ↔ w.testBit j = false := by
  constructor
  · intro eq
    have := congrArg (fun n : Nat => n.testBit j) eq
    simpa [Nat.testBit_two_pow] using this
  · intro zero
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases h : j = k
    · subst k; simp [zero]
    · simp [h]

private theorem isfree (es : List Edge) (w x : Nat) :
    w &&& support x es = 0 ↔ es.any (fun e => w.testBit e.2 && (e.1.1 == x || e.1.2 == x)) = false := by
  induction es with
  | nil => simp [support]
  | cons e es ih =>
    cases h : (e.1.1 == x || e.1.2 == x) <;>
      simp only [support,h,Bool.false_eq_true,↓reduceIte,Nat.and_or_distrib_left,Nat.or_eq_zero_iff,
        Nat.and_zero,true_and,bit_zero,ih,List.any_cons,Bool.and_false,Bool.and_true,Bool.false_or,Bool.or_eq_false_iff]

def quickLines (ms : List Nat) : List Nat :=
  [31] ++ ((List.range 4).flatMap (fun a =>
    (edges.zipIdx.filter (fun t => owned ms a t.2)).map (fun t => exterior t.1 + 2^a))) ++
  ((edges.zipIdx.filter (fun t => !((List.range 4).any (fun a => owned ms a t.2)))).map
    (fun t => exterior t.1)) ++
  ((List.range 5).flatMap (fun a => ((List.range 8).filter (fun x =>
    ms[a]?.getD 0 &&& incident[x]! == 0)).map (fun x => 2^a + 2^(5+x))))

theorem quick_eq (ms : List Nat) : quickLines ms = lines ms := by
  unfold quickLines lines
  congr 1
  apply List.flatMap_congr
  intro a _
  congr 1
  apply List.filter_congr
  intro x hx
  have t := table_ok ⟨x,List.mem_range.mp hx⟩
  rw [t]
  apply Bool.eq_iff_iff.mpr
  simpa only [beq_iff_eq,Bool.not_eq_true',owned] using isfree edges.zipIdx (ms[a]?.getD 0) x

def accepts (ms : List Nat) (v : Nat) : Bool :=
  let ls := quickLines ms
  scan (ls.zip (colours ls v)) 0

theorem colorable (ms : List Nat) (v : Nat) (h : accepts ms v = true) :
    EFL13Completion.Colorable (family ms) := by
  apply EFLK8ColourScan.colorable ms v
  simpa only [accepts,quick_eq,EFLK8ColourScan.accepts] using h

end EFLK8ColourFast
