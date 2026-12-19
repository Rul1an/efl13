module
public import EFL13.M31Three.Case2829P000
public import EFL13.M31Three.Case2829P016
public import EFL13.M31Three.Case2829P032
public import EFL13.M31Three.Case2829P048
public import EFL13.M31Three.Case2829P064
public import EFL13.M31Three.Case2829P080
public import EFL13.M31Three.Case2829P096
public import EFL13.M31Three.Case2829P112
public import EFL13.M31Three.Case2829P128
public import EFL13.M31Three.Case2829P144
public import EFL13.M31Three.Case2829P160
public import EFL13.M31Three.Case2829P176
public import EFL13.M31Three.Case2829P192
public import EFL13.M31Three.Case2829P208
public import EFL13.M31Three.Case2829P224
public import EFL13.M31Three.Case2829P240
public import EFL13.M31Three.Case2829P256
public import EFL13.M31Three.Case2829P272
public import EFL13.M31Three.Case2829P288
@[expose] public section
namespace EFLM31Three.Case2829Result
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case2829
def blocks : List (List Nat) := [EFLM31Three.Case2829P000.sources,EFLM31Three.Case2829P016.sources,EFLM31Three.Case2829P032.sources,EFLM31Three.Case2829P048.sources,EFLM31Three.Case2829P064.sources,EFLM31Three.Case2829P080.sources,EFLM31Three.Case2829P096.sources,EFLM31Three.Case2829P112.sources,EFLM31Three.Case2829P128.sources,EFLM31Three.Case2829P144.sources,EFLM31Three.Case2829P160.sources,EFLM31Three.Case2829P176.sources,EFLM31Three.Case2829P192.sources,EFLM31Three.Case2829P208.sources,EFLM31Three.Case2829P224.sources,EFLM31Three.Case2829P240.sources,EFLM31Three.Case2829P256.sources,EFLM31Three.Case2829P272.sources,EFLM31Three.Case2829P288.sources]
theorem complete (Q : Family) (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4)
    (q3 : count Q 4 = 3) (few : count Q 3 ≤ 18) (eq : EFLMixedPairs.pairs Q = rawFamily es) : EFL13Completion.Colorable Q := by
  obtain ⟨t,mt,sk⟩ := covers g cap q3 (es := es) (by decide +kernel) eq
  rw [quads_eq,bits_eq,odd_eq] at mt
  obtain ⟨a,ma,m⟩ := List.mem_flatMap.mp mt
  have listEq : qs = blocks.flatten := by decide +kernel
  obtain ⟨b,hb,ab⟩ := List.mem_flatten.mp (listEq ▸ ma)
  have all : ∀ b ∈ blocks, ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t) := by
    unfold blocks
    apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case2829P000.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case2829P016.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case2829P032.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case2829P048.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case2829P064.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case2829P080.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case2829P096.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case2829P112.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case2829P128.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case2829P144.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case2829P160.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case2829P176.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case2829P192.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case2829P208.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case2829P224.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case2829P240.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case2829P256.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case2829P272.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case2829P288.solved; simp
  exact all b hb t (List.mem_flatMap.mpr ⟨a,ab,m⟩) Q g sk few
end EFLM31Three.Case2829Result
