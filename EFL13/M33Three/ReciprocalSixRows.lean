module
public import EFL13.M33Three.ReciprocalSixTypes
public import EFL13.M33Three.ReciprocalCodes
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Six
open EFL13Geometry EFL13Completion EFLMask Finset
variable {Q : Family}
set_option maxHeartbeats 6400000

open EFLFastCheck
abbrev Low := Fin 7
abbrev Ticket := ℕ × List ℕ
abbrev Board := List (List Ticket)
def highPairs : List ℕ := [3,5,6,9,10,12,17,18,20,24,33,34,36,40,48]
def doubles (i : Low) := highPairs.map (fun p => 2^(6+i.val) + p)
def must (b : List ℕ) (i : Low) := b.filter (fun v => v.testBit (6+i.val))
def candidates (b : List ℕ) (i : Low) := must b i ++ doubles i
def flags (l : List ℕ) := l.foldr (fun x z => 2^(x%64) ||| z) 0
def ticket (b l : List ℕ) : Ticket :=
  let d := l.filter (fun x => !b.contains x)
  (flags d,d)

def rows (b : List ℕ) (i : Low) : List Ticket :=
  let m := must b i
  let s := candidates b i
  s.flatMap fun x =>
    (s.filter (fun y => decide (x < y) && fkeep x y)).flatMap fun y =>
      ((s.filter (fun z => decide (y < z) && fkeep x z && fkeep y z &&
        m.all (fun u => [x,y,z].contains u)))).map fun z => ticket b [x,y,z]

def walk : Board → ℕ → List ℕ → List (List ℕ)
  | [],_,a => [a]
  | r::rs,u,a => (r.filter (fun p => u &&& p.1 == 0)).flatMap
      (fun p => walk rs (u ||| p.1) (p.2 ++ a))

def Done (b : List ℕ) (s : Board) := ∀ t ∈ walk s 0 b, Seven.Certified t

theorem join {b : List ℕ} {r q : List Ticket} {rs : Board}
    (a : Done b (r::rs)) (c : Done b (q::rs)) : Done b ((r++q)::rs) := by
  intro t m
  rw [walk,List.filter_append,List.flatMap_append,List.mem_append] at m
  exact m.elim (a t) (c t)

theorem noCollision : ∀ i j : Low, i ≠ j → ∀ x ∈ doubles i, ∀ y ∈ doubles j,
    x%64 = y%64 → fkeep x y = false := by decide +kernel

theorem flags_mem (l : List ℕ) (i : ℕ) :
    (flags l).testBit i = true ↔ ∃ x ∈ l, x%64 = i := by
  induction l with
  | nil => simp [flags]
  | cons x l ih =>
    change (2^(x%64) ||| flags l).testBit i = true ↔ _
    simp [Nat.testBit_or,Nat.testBit_two_pow,ih]
end EFL13M33Three.Outside.SmallBook.Six
