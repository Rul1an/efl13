module
public import EFL13.M33Three.ZeroDomains
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Zero
open EFLTree EFLMask EFL13Geometry EFL13Completion Finset

def shape (n f a b c d g ordinary h i j r s t : Nat) : Bool :=
  (n == 3 && (f == 3 || a == 3 || b == 3 || c == 3 || d == 3 || g == 3)) ||
  (decide (f ≤ 1) && decide (a ≤ 1) && decide (b ≤ 1) && decide (c ≤ 1) &&
   decide (d ≤ 1) && decide (g ≤ 1) &&
   ((n == 2 && (ordinary != 1 || ((h == 0 || r == 1) && (i == 0 || s == 1) && (j == 0 || t == 1)))) ||
    (n == 3 && ordinary == 2 && ((i == 1 && s == 0) || (j == 1 && t == 0)))))

namespace Z3
def fits (a : Nat) := shape (overlap 13 a a) (overlap 13 a 7) (overlap 13 a 522) (overlap 13 a 532) (overlap 13 a 608) (overlap 13 a 896) (overlap 13 a 1033) (overlap 13 a 511) (overlap 13 a 512) (overlap 13 a 1024) (overlap 13 a 2048) (overlap 13 a 1) (overlap 13 a 2) (overlap 13 a 4)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
theorem lookup : (shortMasks 13).all (fun a =>
    !(fits a) || ZeroDom3.active.contains a) = true := by decide +kernel

theorem solve {Q : Family} (lin : EFL13Geometry.Linear Q) (σ : Equiv.Perm (Fin 13))
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (all : ∀ L ∈ Q, fits (mask (L.map σ.toEmbedding)) = true) : Colorable Q := by
  apply ZeroDom3.transport lin
  refine ⟨σ,fun L hl => ?_⟩
  let a := L.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes L hl)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have yes : fits (mask a) = true := all L hl
  rw [yes] at ok
  exact List.contains_iff_mem.mp ok
end Z3
namespace Z4
def fits (a : Nat) := shape (overlap 13 a a) (overlap 13 a 7) (overlap 13 a 522) (overlap 13 a 532) (overlap 13 a 608) (overlap 13 a 896) (overlap 13 a 1041) (overlap 13 a 511) (overlap 13 a 512) (overlap 13 a 1024) (overlap 13 a 2048) (overlap 13 a 1) (overlap 13 a 2) (overlap 13 a 4)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
theorem lookup : (shortMasks 13).all (fun a =>
    !(fits a) || ZeroDom4.active.contains a) = true := by decide +kernel

theorem solve {Q : Family} (lin : EFL13Geometry.Linear Q) (σ : Equiv.Perm (Fin 13))
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (all : ∀ L ∈ Q, fits (mask (L.map σ.toEmbedding)) = true) : Colorable Q := by
  apply ZeroDom4.transport lin
  refine ⟨σ,fun L hl => ?_⟩
  let a := L.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes L hl)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have yes : fits (mask a) = true := all L hl
  rw [yes] at ok
  exact List.contains_iff_mem.mp ok
end Z4
namespace Z5
def fits (a : Nat) := shape (overlap 13 a a) (overlap 13 a 7) (overlap 13 a 522) (overlap 13 a 532) (overlap 13 a 608) (overlap 13 a 896) (overlap 13 a 1057) (overlap 13 a 511) (overlap 13 a 512) (overlap 13 a 1024) (overlap 13 a 2048) (overlap 13 a 1) (overlap 13 a 2) (overlap 13 a 4)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
theorem lookup : (shortMasks 13).all (fun a =>
    !(fits a) || ZeroDom5.active.contains a) = true := by decide +kernel

theorem solve {Q : Family} (lin : EFL13Geometry.Linear Q) (σ : Equiv.Perm (Fin 13))
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (all : ∀ L ∈ Q, fits (mask (L.map σ.toEmbedding)) = true) : Colorable Q := by
  apply ZeroDom5.transport lin
  refine ⟨σ,fun L hl => ?_⟩
  let a := L.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes L hl)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have yes : fits (mask a) = true := all L hl
  rw [yes] at ok
  exact List.contains_iff_mem.mp ok
end Z5
end EFL13M33Three.Outside.Regular.Zero
