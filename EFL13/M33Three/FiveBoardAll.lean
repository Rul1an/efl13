module
public import EFL13.M33Three.FiveBoardIndex
public import EFL13.M33Three.FiveBoardCase00
public import EFL13.M33Three.FiveBoardCase01
public import EFL13.M33Three.FiveBoardCase02
public import EFL13.M33Three.FiveBoardCase03
public import EFL13.M33Three.FiveBoardCase04
public import EFL13.M33Three.FiveBoardCase05
public import EFL13.M33Three.FiveBoardCase06
public import EFL13.M33Three.FiveBoardCase07
public import EFL13.M33Three.FiveBoardCase08
public import EFL13.M33Three.FiveBoardCase09
public import EFL13.M33Three.FiveBoardCase10
public import EFL13.M33Three.FiveBoardCase11
public import EFL13.M33Three.FiveBoardCase12
public import EFL13.M33Three.FiveBoardCase13
public import EFL13.M33Three.FiveBoardCase14
public import EFL13.M33Three.FiveBoardCase15
public import EFL13.M33Three.FiveBoardCase16
public import EFL13.M33Three.FiveBoardCase17
public import EFL13.M33Three.FiveBoardCase18
public import EFL13.M33Three.FiveBoardCase19
public import EFL13.M33Three.FiveBoardCase20
public import EFL13.M33Three.FiveBoardCase21
public import EFL13.M33Three.FiveBoardCase22
public import EFL13.M33Three.FiveBoardCase23
public import EFL13.M33Three.FiveBoardCase24
public import EFL13.M33Three.FiveBoardCase25
public import EFL13.M33Three.FiveBoardCase26
public import EFL13.M33Three.FiveBoardCase27
public import EFL13.M33Three.FiveBoardCase28
public import EFL13.M33Three.FiveBoardCase29
public import EFL13.M33Three.FiveBoardCase30
public import EFL13.M33Three.FiveBoardCase31
public import EFL13.M33Three.FiveBoardCase32
public import EFL13.M33Three.FiveBoardCase33
public import EFL13.M33Three.FiveBoardCase34
public import EFL13.M33Three.FiveBoardCase35

@[expose] public section
namespace EFL13M33Three.FiveBoard
open EFL13Geometry EFL13Completion Finset BKW
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem atlas : ∀ p ∈ frames, Solved p := byFrame
  C00.closedFrame C01.closedFrame C02.closedFrame C03.closedFrame C04.closedFrame C05.closedFrame C06.closedFrame C07.closedFrame C08.closedFrame C09.closedFrame C10.closedFrame C11.closedFrame C12.closedFrame C13.closedFrame C14.closedFrame C15.closedFrame C16.closedFrame C17.closedFrame C18.closedFrame C19.closedFrame C20.closedFrame C21.closedFrame C22.closedFrame C23.closedFrame C24.closedFrame C25.closedFrame C26.closedFrame C27.closedFrame C28.closedFrame C29.closedFrame C30.closedFrame C31.closedFrame C32.closedFrame C33.closedFrame C34.closedFrame C35.closedFrame
theorem highFour {A B C : Line} {D : Point → Finset Nat}
    (ha : A.card = 2) (hb : B.card = 4) (hc : C.card = 4) (h : Rules A B C D) :
    PaintRows A B C D := complete atlas ha hb hc h
end EFL13M33Three.FiveBoard
