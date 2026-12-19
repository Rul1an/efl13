module
public import EFL13.M31Three.Case15585P000
public import EFL13.M31Three.Case15585P016
public import EFL13.M31Three.Case15585P032
public import EFL13.M31Three.Case15585P048
public import EFL13.M31Three.Case15585P064
public import EFL13.M31Three.Case15585P080
public import EFL13.M31Three.Case15585P096
public import EFL13.M31Three.Case15585P112
public import EFL13.M31Three.Case15585P128
public import EFL13.M31Three.Case15585P144
public import EFL13.M31Three.Case15585P160
public import EFL13.M31Three.Case15585P176
public import EFL13.M31Three.Case15585P192
public import EFL13.M31Three.Case15585P208
public import EFL13.M31Three.Case15585P224
public import EFL13.M31Three.Case15585P240
public import EFL13.M31Three.Case15585P256
@[expose] public section
namespace EFLM31Three.Case15585Result
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case15585
def blocks : List (List Nat) := [EFLM31Three.Case15585P000.sources,EFLM31Three.Case15585P016.sources,EFLM31Three.Case15585P032.sources,EFLM31Three.Case15585P048.sources,EFLM31Three.Case15585P064.sources,EFLM31Three.Case15585P080.sources,EFLM31Three.Case15585P096.sources,EFLM31Three.Case15585P112.sources,EFLM31Three.Case15585P128.sources,EFLM31Three.Case15585P144.sources,EFLM31Three.Case15585P160.sources,EFLM31Three.Case15585P176.sources,EFLM31Three.Case15585P192.sources,EFLM31Three.Case15585P208.sources,EFLM31Three.Case15585P224.sources,EFLM31Three.Case15585P240.sources,EFLM31Three.Case15585P256.sources]
theorem complete (Q : Family) (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4)
    (q3 : count Q 4 = 3) (few : count Q 3 ≤ 18) (eq : EFLMixedPairs.pairs Q = rawFamily es) : EFL13Completion.Colorable Q := by
  obtain ⟨t,mt,sk⟩ := covers g cap q3 (es := es) (by decide +kernel) eq
  rw [quads_eq,bits_eq,odd_eq] at mt
  obtain ⟨a,ma,m⟩ := List.mem_flatMap.mp mt
  have listEq : qs = blocks.flatten := by decide +kernel
  obtain ⟨b,hb,ab⟩ := List.mem_flatten.mp (listEq ▸ ma)
  have all : ∀ b ∈ blocks, ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t) := by
    unfold blocks
    apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case15585P000.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case15585P016.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case15585P032.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case15585P048.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case15585P064.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case15585P080.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case15585P096.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case15585P112.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case15585P128.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case15585P144.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case15585P160.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case15585P176.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case15585P192.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case15585P208.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case15585P224.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case15585P240.solved; apply cons_all (P := fun b => ∀ t ∈ EFLM29Three.Check.part o f b qs, Sol (es ++ triple t)) EFLM31Three.Case15585P256.solved; simp
  exact all b hb t (List.mem_flatMap.mpr ⟨a,ab,m⟩) Q g sk few
end EFLM31Three.Case15585Result
