module
public import EFL13.M33Three.ReciprocalTwoBatchAfter3744
public import EFL13.M33Three.ReciprocalTwoBatchRemainingEven
@[expose] public section

namespace Erdos19.ViaFirstOdd
open EFL13M33Three.QuadNine.Walk10
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
theorem exactTen : oddTail = [(39, 21, 17, 1, 0),(41, 24, 16, 1, 0),(43, 27, 15, 1, 0),(45, 30, 14, 1, 0),(47, 33, 13, 1, 0),(49, 36, 12, 1, 0),(51, 39, 11, 1, 0),(53, 42, 10, 1, 0),(55, 45, 9, 1, 0),(57, 48, 8, 1, 0)] := by
  decide +kernel

theorem graphTen (remaining : LastRows.Solves oddTail) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply graph44
  intro Q sz lin cov cap mem _ _ _ _ _ _
  exact LastRows.combine LastRows.checkedEven remaining sz lin cov cap mem

end Erdos19.ViaFirstOdd
