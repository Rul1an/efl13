module
public import EFL13.M33Three.ReciprocalTwoBatchAfterEven
public import EFL13.M33Three.ReciprocalTwoBatchLongOddViaMixed
@[expose] public section

namespace Erdos19
set_option autoImplicit false

theorem erdos_19.variants.thirteen :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  exact ViaFirstOdd.graphTen EFL13M33Three.QuadNine.Walk10.LastRows.checkedOddMixed

#print axioms erdos_19.variants.thirteen

end Erdos19
