module
public import EFL13.M33Three.Cost129Tables
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost129
open EFLTree EFLMask EFL13Geometry EFL13Completion Finset

def shape (n a b c d f g u v w : Nat) : Bool :=
  (n == 3 && (a == 3 || b == 3 || c == 3 || d == 3 || f == 3 || g == 3)) ||
  (decide (a ≤ 1) && decide (b ≤ 1) && decide (c ≤ 1) && decide (d ≤ 1) &&
   decide (f ≤ 1) && decide (g ≤ 1) &&
   ((n == 2 && decide (u ≤ 1)) ||
    (n == 3 && w == 0 && ((u == 2 && v == 1) || (u == 0 && v == 2)))))

def fits (p q r a : Nat) := shape (overlap 13 a a)
  (overlap 13 a p) (overlap 13 a q) (overlap 13 a 560) (overlap 13 a 704)
  (overlap 13 a 1104) (overlap 13 a r) (overlap 13 a 15) (overlap 13 a 496) (overlap 13 a 1536)

namespace Case0
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
theorem lookup : (shortMasks 13).all (fun a =>
    !(fits 19 28 1184 a) || Cost129Tab0.active.contains a) = true := by decide +kernel

theorem solve {Q : Family} (lin : EFL13Geometry.Linear Q) (σ : Equiv.Perm (Fin 13))
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (all : ∀ L ∈ Q, fits 19 28 1184 (mask (L.map σ.toEmbedding)) = true) : Colorable Q := by
  apply Cost129Tab0.transport lin
  refine ⟨σ,fun L hl => ?_⟩
  let a := L.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes L hl)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have yes : fits 19 28 1184 (mask a) = true := all L hl
  rw [yes] at ok
  exact List.contains_iff_mem.mp ok
end Case0

namespace Case1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
theorem lookup : (shortMasks 13).all (fun a =>
    !(fits 35 44 1184 a) || Cost129Tab1.active.contains a) = true := by decide +kernel

theorem solve {Q : Family} (lin : EFL13Geometry.Linear Q) (σ : Equiv.Perm (Fin 13))
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (all : ∀ L ∈ Q, fits 35 44 1184 (mask (L.map σ.toEmbedding)) = true) : Colorable Q := by
  apply Cost129Tab1.transport lin
  refine ⟨σ,fun L hl => ?_⟩
  let a := L.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes L hl)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have yes : fits 35 44 1184 (mask a) = true := all L hl
  rw [yes] at ok
  exact List.contains_iff_mem.mp ok
end Case1

namespace Case2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
theorem lookup : (shortMasks 13).all (fun a =>
    !(fits 67 76 1184 a) || Cost129Tab2.active.contains a) = true := by decide +kernel

theorem solve {Q : Family} (lin : EFL13Geometry.Linear Q) (σ : Equiv.Perm (Fin 13))
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (all : ∀ L ∈ Q, fits 67 76 1184 (mask (L.map σ.toEmbedding)) = true) : Colorable Q := by
  apply Cost129Tab2.transport lin
  refine ⟨σ,fun L hl => ?_⟩
  let a := L.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes L hl)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have yes : fits 67 76 1184 (mask a) = true := all L hl
  rw [yes] at ok
  exact List.contains_iff_mem.mp ok
end Case2

namespace Case3
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
theorem lookup : (shortMasks 13).all (fun a =>
    !(fits 131 140 1184 a) || Cost129Tab3.active.contains a) = true := by decide +kernel

theorem solve {Q : Family} (lin : EFL13Geometry.Linear Q) (σ : Equiv.Perm (Fin 13))
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (all : ∀ L ∈ Q, fits 131 140 1184 (mask (L.map σ.toEmbedding)) = true) : Colorable Q := by
  apply Cost129Tab3.transport lin
  refine ⟨σ,fun L hl => ?_⟩
  let a := L.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes L hl)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have yes : fits 131 140 1184 (mask a) = true := all L hl
  rw [yes] at ok
  exact List.contains_iff_mem.mp ok
end Case3

namespace Case4
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
theorem lookup : (shortMasks 13).all (fun a =>
    !(fits 259 268 1184 a) || Cost129Tab4.active.contains a) = true := by decide +kernel

theorem solve {Q : Family} (lin : EFL13Geometry.Linear Q) (σ : Equiv.Perm (Fin 13))
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (all : ∀ L ∈ Q, fits 259 268 1184 (mask (L.map σ.toEmbedding)) = true) : Colorable Q := by
  apply Cost129Tab4.transport lin
  refine ⟨σ,fun L hl => ?_⟩
  let a := L.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes L hl)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have yes : fits 259 268 1184 (mask a) = true := all L hl
  rw [yes] at ok
  exact List.contains_iff_mem.mp ok
end Case4

namespace Case5
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
theorem lookup : (shortMasks 13).all (fun a =>
    !(fits 19 28 1312 a) || Cost129Tab5.active.contains a) = true := by decide +kernel

theorem solve {Q : Family} (lin : EFL13Geometry.Linear Q) (σ : Equiv.Perm (Fin 13))
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (all : ∀ L ∈ Q, fits 19 28 1312 (mask (L.map σ.toEmbedding)) = true) : Colorable Q := by
  apply Cost129Tab5.transport lin
  refine ⟨σ,fun L hl => ?_⟩
  let a := L.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes L hl)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have yes : fits 19 28 1312 (mask a) = true := all L hl
  rw [yes] at ok
  exact List.contains_iff_mem.mp ok
end Case5

namespace Case6
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
theorem lookup : (shortMasks 13).all (fun a =>
    !(fits 35 44 1312 a) || Cost129Tab6.active.contains a) = true := by decide +kernel

theorem solve {Q : Family} (lin : EFL13Geometry.Linear Q) (σ : Equiv.Perm (Fin 13))
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (all : ∀ L ∈ Q, fits 35 44 1312 (mask (L.map σ.toEmbedding)) = true) : Colorable Q := by
  apply Cost129Tab6.transport lin
  refine ⟨σ,fun L hl => ?_⟩
  let a := L.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes L hl)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have yes : fits 35 44 1312 (mask a) = true := all L hl
  rw [yes] at ok
  exact List.contains_iff_mem.mp ok
end Case6

namespace Case7
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
theorem lookup : (shortMasks 13).all (fun a =>
    !(fits 67 76 1312 a) || Cost129Tab7.active.contains a) = true := by decide +kernel

theorem solve {Q : Family} (lin : EFL13Geometry.Linear Q) (σ : Equiv.Perm (Fin 13))
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (all : ∀ L ∈ Q, fits 67 76 1312 (mask (L.map σ.toEmbedding)) = true) : Colorable Q := by
  apply Cost129Tab7.transport lin
  refine ⟨σ,fun L hl => ?_⟩
  let a := L.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes L hl)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have yes : fits 67 76 1312 (mask a) = true := all L hl
  rw [yes] at ok
  exact List.contains_iff_mem.mp ok
end Case7

namespace Case8
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
theorem lookup : (shortMasks 13).all (fun a =>
    !(fits 131 140 1312 a) || Cost129Tab8.active.contains a) = true := by decide +kernel

theorem solve {Q : Family} (lin : EFL13Geometry.Linear Q) (σ : Equiv.Perm (Fin 13))
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (all : ∀ L ∈ Q, fits 131 140 1312 (mask (L.map σ.toEmbedding)) = true) : Colorable Q := by
  apply Cost129Tab8.transport lin
  refine ⟨σ,fun L hl => ?_⟩
  let a := L.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes L hl)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have yes : fits 131 140 1312 (mask a) = true := all L hl
  rw [yes] at ok
  exact List.contains_iff_mem.mp ok
end Case8

namespace Case9
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
theorem lookup : (shortMasks 13).all (fun a =>
    !(fits 259 268 1312 a) || Cost129Tab9.active.contains a) = true := by decide +kernel

theorem solve {Q : Family} (lin : EFL13Geometry.Linear Q) (σ : Equiv.Perm (Fin 13))
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (all : ∀ L ∈ Q, fits 259 268 1312 (mask (L.map σ.toEmbedding)) = true) : Colorable Q := by
  apply Cost129Tab9.transport lin
  refine ⟨σ,fun L hl => ?_⟩
  let a := L.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes L hl)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have yes : fits 259 268 1312 (mask a) = true := all L hl
  rw [yes] at ok
  exact List.contains_iff_mem.mp ok
end Case9
end EFL13M33Three.Outside.Regular.Cost129
