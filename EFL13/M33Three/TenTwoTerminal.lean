module
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Sublists
public import EFL13.M33Three.TenTwoStep
public import EFL13.M33Three.TenHubTransport

@[expose] public section
namespace EFL13M33Three.TenTwo
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside Finset

/-- All 165 potential triples on the eleven labelled low points. -/
def lowMasks := ((List.range' 2 11).flatMap (fun x => ((List.range' (x+1) (12-x)).flatMap
  (fun y => (List.range' (y+1) (12-y)).map (fun z => mask x ||| mask y ||| mask z)))))

def bounded (F : Family) :=
  decide (∀ x : Fin 13, 2 ≤ x.val → (F.filter (x ∈ ·)).card ≤ 2)
def admissible (front : List Nat) (m : Nat) :=
  front.all (fun n => decide ((line n ∩ line m).card ≤ 1)) &&
  bounded (insert (line m) (decoded front))
def extendible (s : State) (ms : List Nat) :=
  bounded (decoded (s.1++s.2++ms)) &&
    ms.all (fun m => ms.all (fun n => m==n || decide ((line n ∩ line m).card ≤ 1)))

def extras (s : State) (r : Nat) :=
  (((lowMasks.filter (admissible (s.1++s.2))).sublistsLen r).filter (extendible s))
def key (s : State) (ms : List Nat) := List.insertionSort (· ≤ ·) (s.1 ++ s.2 ++ ms)
def terminal (s : State) (r : Nat) := (extras s r).all (fun ms => TenHubBook.keys.contains (key s ms))

theorem terminal_colour {s : State} {r : Nat} (ok : terminal s r = true)
    {ms : List Nat} (inList : ms ∈ extras s r) {Q : Family} (lin : Linear Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (σ : Equiv.Perm (Fin 13))
    (all : permFamily σ (tri Q) = decoded (s.1++s.2++ms)) : EFL13Completion.Colorable Q := by
  apply TenHubBook.physical lin sz cap
  refine ⟨key s ms,List.contains_iff_mem.mp (List.all_eq_true.mp ok ms inList),σ,?_⟩
  rw [all]
  unfold decoded key
  congr 1
  ext n
  simp
end EFL13M33Three.TenTwo
