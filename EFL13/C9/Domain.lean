module
public import EFL13.C9.Catalogue
@[expose] public section

namespace EFL13C9
open Finset EFL13Geometry EFL13Completion EFL13RankSixCatalogue

abbrev Slot := Fin 6
abbrev Row := Slot × Slot × Slot
abbrev Key := Row × Row × Row

def rowList (r : Row) : List Slot := [r.1, r.2.1, r.2.2]

def legal (i : Slot) (r : Row) : Prop :=
  (∀ a ∈ rowList r, a = i ∨ 3 ≤ a.val) ∧ (rowList r).Nodup

instance (i : Slot) (r : Row) : Decidable (legal i r) :=
  inferInstanceAs (Decidable ((∀ a ∈ rowList r, a = i ∨ 3 ≤ a.val) ∧ (rowList r).Nodup))

def columns (k : Key) : List (List Slot) :=
  [[k.1.1,k.2.1.1,k.2.2.1], [k.1.2.1,k.2.1.2.1,k.2.2.2.1], [k.1.2.2,k.2.1.2.2,k.2.2.2.2]]

def front : List Row := [(0,3,4), (3,4,5)]

/-- Intrinsic constraints on the nine anchor slots of the complete bipartite graph
between W={1,2,3} and T={4,5,6}. The W-pair avoiding W_i has slot i.
The representative convention fixes one of two normalized first rows. -/
def Domain (k : Key) : Prop :=
  k.1 ∈ front ∧ legal 0 k.1 ∧ legal 1 k.2.1 ∧ legal 2 k.2.2 ∧
  (∀ c ∈ columns k, c.Nodup) ∧
  (∀ a ∈ ([3,4,5] : List Slot), a ∈ rowList k.1 ++ rowList k.2.1 ++ rowList k.2.2)

def candidateRows (i : Slot) : List Row :=
  ((List.finRange 6).flatMap fun a => (List.finRange 6).flatMap fun b =>
    (List.finRange 6).map fun c => (a,b,c)).filter fun r => decide (legal i r)

theorem mem_candidates {i : Slot} {r : Row} : r ∈ candidateRows i ↔ legal i r := by
  rcases r with ⟨a,b,c⟩
  simp [candidateRows, List.mem_finRange]

def restGood (k : Key) : Prop :=
  (∀ c ∈ columns k, c.Nodup) ∧
  (∀ a ∈ ([3,4,5] : List Slot), a ∈ rowList k.1 ++ rowList k.2.1 ++ rowList k.2.2)

instance (k : Key) : Decidable (restGood k) := inferInstanceAs
  (Decidable ((∀ c ∈ columns k, c.Nodup) ∧
    (∀ a ∈ ([3,4,5] : List Slot), a ∈ rowList k.1 ++ rowList k.2.1 ++ rowList k.2.2)))

def lastRows (a b : Row) : List Row := (candidateRows 2).filter (fun c => decide (restGood (a,b,c)))

theorem mem_lastRows {a b c : Row} : c ∈ lastRows a b ↔ legal 2 c ∧ restGood (a,b,c) := by
  simp [lastRows, mem_candidates]

/-- Mask and anchor slot for the W-pairs and the nine anchored exterior crosses. -/
def anchored (k : Key) : List (Nat × Slot) :=
  [(12,0),(10,1),(6,2),
   (18,k.1.1),(34,k.1.2.1),(66,k.1.2.2),
   (20,k.2.1.1),(36,k.2.1.2.1),(68,k.2.1.2.2),
   (24,k.2.2.1),(40,k.2.2.2.1),(72,k.2.2.2.2)]

def masks (k : Key) : List Nat :=
  [8064,112,3,5,9,17,33,65] ++
    (anchored k).map (fun (b,a) => b + 2^(7+a.val)) ++
    (List.finRange 6).flatMap (fun a =>
      ((List.range 7).filter fun x =>
        !(anchored k).any (fun (b,s) => a == s && b.testBit x)).map
          (fun x => 2^x + 2^(7+a.val)))

def maskFamily (ms : List Nat) : Family := (ms.map line).toFinset

/-- The family contains the anchor, the seven exterior lines left out of
anchor slots, the twelve slot-lines, and the uncovered anchor/outside pairs. -/
def geometry (k : Key) : Family := maskFamily (masks k)

theorem maskFamily_representatives (i : Fin 14) :
    maskFamily ((representatives i).map Prod.fst) = family (representatives i) := by
  simp [maskFamily, family, List.map_map, Function.comp_def]


end EFL13C9
