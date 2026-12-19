module
public import EFL13.Rank5Local.K8ColourScan
@[expose] public section

namespace EFLRestColours
open Finset EFLMask EFLK8Packing EFLK8ColourScan

def rawFamily (ls : List Nat) := (ls.map (decode 13)).toFinset

theorem rawSound (ls : List Nat) (cs : List (Fin 13)) (len : ls.length = cs.length)
    (test : ok (ls.zip cs) = true) : EFL13Completion.Colorable (rawFamily ls) := by
  classical
  let ps := ls.zip cs
  have support (L : ↥(rawFamily ls)) : ∃ p ∈ ps, decode 13 p.1 = L.val := by
    obtain ⟨m,hm,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp L.property)
    have mem : m ∈ ps.map Prod.fst := by
      change m ∈ (ls.zip cs).map Prod.fst
      rw [List.map_fst_zip len.le]
      exact hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact ⟨p,hp,eq⟩
  let pick (L : ↥(rawFamily ls)) := (support L).choose
  have spec (L : ↥(rawFamily ls)) := (support L).choose_spec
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
  have bit (A : ↥(rawFamily ls)) (ha : x ∈ A.val) : (pick A).1.testBit x.val = true := by
    rw [← (spec A).2] at ha
    exact (mem_filter.mp ha).2
  have wrong := congrArg (fun m : ℕ => m.testBit x.val) zero
  simp [Nat.testBit_and,bit L hx,bit M hy] at wrong


/-- Entries of a key are read in base six, with zero denoting an exterior line. -/
def attach : List Nat → Nat → List (Nat × Nat)
  | [],_ => []
  | l::ls,k => (l,k%6)::attach ls (k/6)

def lineMasks (space : List Nat) (k : Nat) : List Nat :=
  let assignments := attach space k
  31 :: (assignments.map (fun (l,c) => (l <<< 5) ||| (if c=0 then 0 else 1 <<< (c-1))) ++
    (List.range 5).flatMap (fun a =>
      ((List.range 8).filter (fun x => !assignments.any (fun (l,c) =>
        c == a+1 && l.testBit x))).map (fun x => (1 <<< a) ||| (1 <<< (5+x)))))

def checked (space : List Nat) (p : Nat × Nat) :=
  let ls := lineMasks space p.1
  scan (ls.zip (colours ls p.2)) 0

def covered (space : List Nat) (keys : List (Nat × Nat)) :=
  ∀ p ∈ keys, EFL13Completion.Colorable (rawFamily (lineMasks space p.1))

theorem covered_of_check (space : List Nat) (keys : List (Nat × Nat))
    (h : keys.all (checked space) = true) : covered space keys := by
  intro p hp
  exact rawSound _ _ (length_colours _ _) (ok_of_scan _ (List.all_eq_true.mp h p hp))

end EFLRestColours
