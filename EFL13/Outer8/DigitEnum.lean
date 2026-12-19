module
public import EFL13.Outer8.Encode
@[expose] public section
namespace EFLOuter8
open Finset EFLMask EFLRestColours
def codes : List Nat → List Nat
  | [] => [0]
  | m::ms =>
    (if 3 ≤ (decode 8 m).card then [0] else List.range 6).flatMap (fun a =>
      (codes ms).map (fun k => a+6*k))

theorem pack_mem_codes (space : List Nat) (key : Nat → Fin 6)
    (fixed : ∀ m ∈ space, 3 ≤ (decode 8 m).card → key m = 0) : pack space key ∈ codes space := by
  induction space with
  | nil => simp [pack,codes]
  | cons m ms ih =>
    have opt : (key m).val ∈ (if 3 ≤ (decode 8 m).card then [0] else List.range 6) := by
      split
      next h => simp [fixed m (List.mem_cons_self ..) h]
      next => exact List.mem_range.mpr (key m).isLt
    exact List.mem_flatMap.mpr ⟨_,opt,List.mem_map.mpr ⟨_,ih (fun l h => fixed l (List.mem_cons_of_mem _ h)),rfl⟩⟩

def goodCodes (space : List Nat) (ks : List Nat) := ∀ k ∈ ks, EFL13Completion.Colorable (rawFamily (lineMasks space k))
theorem direct {space : List Nat} (rs : List (Nat × Nat)) (ok : covered space rs) : goodCodes space (rs.map Prod.fst) := by
  intro k mem
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp mem
  exact ok p h
theorem append_good {s a b : List Nat} (ha : goodCodes s a) (hb : goodCodes s b) : goodCodes s (a++b) :=
  fun k mem => (List.mem_append.mp mem).elim (ha k) (hb k)
end EFLOuter8
