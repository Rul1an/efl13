module
public import EFL13.M33Three.QuadNineStageCheck
public import EFL13.M33Three.QuadNineRowScan
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
namespace Track
abbrev Shelf := List (List Four)
def place (n : ℕ) (q : Four) (gs : Shelf) (r : Rep) (z : ℕ) :=
  match gs[z >>> 58]? with
  | none => false
  | some g =>
    match g[(z >>> 52) &&& 63]? with
    | none => false
    | some t => stageOK n q r t (z &&& 4503599627370495)
def checkParent (n k : ℕ) (gs : Shelf) (q : Four) (zs : List ℕ) :=
  scanMoves (place n q gs) (EFLSlots.matches k (EFLOuter.gen (stageUsed n q) 9 2 511)) zs
def checkAll (n k : ℕ) (gs : Shelf) : List Four → List (List ℕ) → Bool
  | [], [] => true
  | q :: qs, zs :: zss => checkParent n k gs q zs && checkAll n k gs qs zss
  | _, _ => false
def Pass (n k : ℕ) (gs : Shelf) (qs : List Four) :=
  ∀ q ∈ qs, StageParent n k q gs.flatten

variable {n k : ℕ} {gs : Shelf} {q : Four} {zs : List ℕ} {qs : List Four}
theorem hit (ok : checkParent n k gs q zs = true) : StageParent n k q gs.flatten := by
  intro r hr
  obtain ⟨z,h⟩ := readScan ok hr
  unfold place at h
  split at h
  · contradiction
  next g e =>
    split at h
    · contradiction
    next t f =>
      exact ⟨t,List.mem_flatten.mpr ⟨g,List.mem_of_getElem? e,List.mem_of_getElem? f⟩,stageOK_sound h⟩

theorem read (zss : List (List ℕ)) (ok : checkAll n k gs qs zss = true) : Pass n k gs qs := by
  intro q h
  induction qs generalizing zss with
  | nil => simp at h
  | cons x xs ih =>
    cases zss with
    | nil => simp [checkAll] at ok
    | cons z zs =>
      rw [checkAll,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp h with rfl|m
      · exact hit ok.1
      · exact ih zs ok.2 m

theorem cat {u v : List Four} (a : Pass n k gs u) (b : Pass n k gs v) :
    Pass n k gs (u ++ v) := by
  intro x h
  exact (List.mem_append.mp h).elim (a x) (b x)

theorem combine {rest : Shelf} (a : Pass n k gs qs) (b : Pass n k gs rest.flatten) :
    Pass n k gs (qs :: rest).flatten := by
  rw [List.flatten_cons]
  exact cat a b
theorem nil : Pass n k gs [] := by intro x h; simp at h

end Track
end EFL13M33Three.QuadNine.NineRows
