module
public import EFL13.M33Three.ReciprocalTwoBatchAfter37
public import EFL13.M33Three.ReciprocalTwoBatchSeventeenAll
@[expose] public section
namespace Erdos19.ViaFirstOdd
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Stars
open EFL13M33Three.Outside EFL13M33Three.TenLinkedGrowth Finset
open EFL13M33Three.QuadNine.Walk10
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open EFL13M33Three.QuadNine
def after44Rows := rest37.filter fun t => decide (t ∉ Selective.fourthRow)

theorem exactRows : after44Rows = [(39, 21, 17, 1, 0),(41, 24, 16, 1, 0),(43, 27, 15, 1, 0),(45, 30, 14, 1, 0),(46, 30, 16, 0, 0),(47, 33, 13, 1, 0),(48, 33, 15, 0, 0),(49, 36, 12, 1, 0),(50, 36, 14, 0, 0),(51, 39, 11, 1, 0),(53, 42, 10, 1, 0),(55, 45, 9, 1, 0),(57, 48, 8, 1, 0)] := by
  decide +kernel

theorem graph44 (remaining : Remaining after44Rows) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 := by
  apply graph37
  intro Q sz lin cov cap mem a b c d e f
  by_cases here : TwoCut.row Q ∈ Selective.fourthRow
  · exact Selective.fourthClosed seventeenAll lin sz cap here
  exact remaining Q sz lin cov cap (List.mem_filter.mpr ⟨mem,decide_eq_true here⟩) a b c d e f

theorem graphAfter44 (panels : SixSwapPanels) (banks : SharedBanks) (short : ShortCross) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber = 13 :=
  graphTarget (fun lin sz cap eq => seventeenAll lin sz cap eq) panels banks short

end Erdos19.ViaFirstOdd
