module
public import EFL13.M33Three.QuadSixAB
@[expose] public section

namespace EFL13M33Three.NineMatch
open EFL13M33Stars EFLPairDerivation EFLPaintedLeaf
abbrev Pairing := List (Nat × Nat)

def pairings : List Nat → List Pairing
  | [] => [[]]
  | x :: xs => xs.flatMap (fun y =>
      (pairings (xs.erase y)).map (fun p => (x,y) :: p))
termination_by xs => xs.length
decreasing_by exact Nat.lt_succ_of_le List.length_erase_le

def options (j : Nat) (p : Nat × Nat) : List Nat :=
  let x := mask (7+p.1)
  let y := mask (7+p.2)
  (List.range 7).filterMap fun k =>
    let z := mask k
    if [x ||| y,z ||| x,z ||| y].all (SixAB.whole j).contains then some (x ||| y ||| z) else none

def choices (j : Nat) : Pairing → List (List Nat)
  | [] => [[]]
  | p :: ps => (options j p).flatMap (fun t => (choices j ps).map (t :: ·))

def whole (j : Nat) (added : List Nat) := (SixAB.whole j).filter (fun n => added.all (fun a => n &&& a != n)) ++ added
abbrev Witness := List Nat × List (List Nat)
def check (j : Nat) (w : Witness) :=
  let ms := whole j w.1
  bounded ms && accepts ms w.2 (paintedBits w.2)

theorem paint {j : Nat} {p : Pairing} {data : List Witness}
    (valid : data.all (check j) = true)
    (exhaust : (choices j p).all (data.map Prod.fst).contains = true)
    {a : List Nat} (ha : a ∈ choices j p) : CoreSol (decoded (whole j a)) := by
  obtain ⟨e,he,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp exhaust a ha))
  obtain ⟨s,c⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid _ he)
  exact eq ▸ sound (.leaf s c)

end EFL13M33Three.NineMatch
