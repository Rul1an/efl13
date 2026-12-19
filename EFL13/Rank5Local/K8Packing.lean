module
public import EFL13.Decode
public import EFL13.PairCompletion
@[expose] public section

namespace EFLK8Packing
open Finset EFLMask

abbrev Record := Nat × Fin 13

/-- Edges are indexed lexicographically on the eight exterior points. -/
def edges := (List.range 8).flatMap (fun x => ((List.range 8).filter (x < ·)).map (fun y => (x,y)))
def exterior (e : Nat × Nat) := 2^(5+e.1) + 2^(5+e.2)
def owned (ms : List Nat) (a i : Nat) := (ms[a]?.getD 0).testBit i
def lines (ms : List Nat) : List Nat :=
  [31] ++ ((List.range 4).flatMap (fun a =>
    (edges.zipIdx.filter (fun t => owned ms a t.2)).map (fun t => exterior t.1 + 2^a))) ++
  ((edges.zipIdx.filter (fun t => !((List.range 4).any (fun a => owned ms a t.2)))).map
    (fun t => exterior t.1)) ++
  ((List.range 5).flatMap (fun a => ((List.range 8).filter (fun x =>
    !edges.zipIdx.any (fun t => owned ms a t.2 && (t.1.1 == x || t.1.2 == x)))).map
    (fun x => 2^a + 2^(5+x))))

def family (ms : List Nat) := ((lines ms).map (decode 13)).toFinset
def ok (ps : List Record) := ps.all (fun p => ps.all (fun q =>
  p.1 == q.1 || p.2 != q.2 || (p.1 &&& q.1) == 0))

theorem sound (ms : List Nat) (cs : List (Fin 13)) (len : (lines ms).length = cs.length)
    (test : ok ((lines ms).zip cs) = true) : EFL13Completion.Colorable (family ms) := by
  classical
  let ps := (lines ms).zip cs
  have support (L : ↥(family ms)) : ∃ p ∈ ps, decode 13 p.1 = L.val := by
    obtain ⟨m,hm,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp L.property)
    have mem : m ∈ ps.map Prod.fst := by
      change m ∈ ((lines ms).zip cs).map Prod.fst
      rw [List.map_fst_zip len.le]
      exact hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact ⟨p,hp,eq⟩
  let pick (L : ↥(family ms)) := (support L).choose
  have spec (L : ↥(family ms)) := (support L).choose_spec
  refine ⟨fun L => (pick L).2, ?_⟩
  intro L M ne meet same
  have h := List.all_eq_true.mp (List.all_eq_true.mp test _ (spec L).1) _ (spec M).1
  change _ = _ at same
  have nm : (pick L).1 ≠ (pick M).1 := by
    intro eq
    exact ne (Subtype.ext ((spec L).2.symm.trans ((congrArg (decode 13) eq).trans (spec M).2)))
  have zero : ((pick L).1 &&& (pick M).1) = 0 := by
    simpa [pick,nm,same] using h
  obtain ⟨x,hx,hy⟩ := meet
  have bit (A : ↥(family ms)) (ha : x ∈ A.val) : (pick A).1.testBit x.val = true := by
    rw [← (spec A).2] at ha
    exact (mem_filter.mp ha).2
  have wrong := congrArg (fun m : ℕ => m.testBit x.val) zero
  simp [Nat.testBit_and,bit L hx,bit M hy] at wrong

end EFLK8Packing
