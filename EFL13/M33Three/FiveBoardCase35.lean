module
public import EFL13.M33Three.FiveBans
public import EFL13.M33Three.FiveRupCase35

@[expose] public section
namespace EFL13M33Three.FiveBoard.C35
open FiveRup FiveRup.P35
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def frame : Shape := ⟨4,2,0,0,0⟩
def hints0 : List (Sum Nat Ban) := [.inr (.point 0 [0, 1]),.inr (.point 0 [0, 2]),.inr (.point 0 [0, 3]),.inr (.point 0 [1, 2]),.inr (.point 0 [1, 3]),.inr (.point 0 [2, 3]),.inr (.point 1 [0, 1]),.inr (.point 1 [0, 2]),.inr (.point 1 [0, 3]),.inr (.point 1 [1, 2]),.inr (.point 1 [1, 3]),.inr (.point 1 [2, 3]),.inr (.point 2 [0, 1, 2]),.inr (.point 2 [0, 1, 3]),.inr (.point 2 [0, 2, 3]),.inr (.point 2 [1, 2, 3]),.inr (.point 3 [0, 1, 2]),.inr (.point 3 [0, 1, 3]),.inr (.point 3 [0, 2, 3]),.inr (.point 3 [1, 2, 3]),.inr (.common 0 1 0),.inr (.common 0 1 1),.inr (.common 0 1 2),.inr (.common 0 1 3),.inr (.common 0 2 0),.inr (.common 0 2 1),.inr (.common 0 2 2),.inr (.common 0 2 3),.inr (.common 0 3 0),.inr (.common 0 3 1),.inr (.common 0 3 2),.inr (.common 0 3 3),.inr (.common 1 2 0),.inr (.common 1 2 1),.inr (.common 1 2 2),.inr (.common 1 2 3),.inr (.common 1 3 0),.inr (.common 1 3 1),.inr (.common 1 3 2),.inr (.common 1 3 3),.inr (.common 2 3 0),.inr (.common 2 3 1),.inr (.common 2 3 2),.inr (.common 2 3 3),.inl 934321,.inl 492145,.inl 319924,.inl 740498,.inl 492146,.inl 936147,.inl 445587,.inl 493779,.inl 639891,.inl 824172,.inl 886995,.inl 823932,.inl 236844,.inl 235644,.inl 642147,.inl 934371,.inl 885987,.inl 825132,.inl 738531,.inl 443235,.inl 728172,.inl 811452,.inl 922476,.inl 222396,.inl 885985,.inl 442801,.inl 811441,.inl 492246,.inl 825654,.inl 922038,.inl 124473,.inl 445591,.inl 885463,.inl 885613,.inl 886999,.inl 492247,.inl 922087,.inl 186151,.inl 467389,.inl 725479,.inl 234727,.inl 639602,.inl 578162,.inl 442806,.inl 934814,.inl 934379,.inl 738878,.inl 738539,.inl 737771,.inl 443243,.inl 725630,.inl 187499,.inl 186155,.inl 740499,.inl 885603,.inl 494691,.inl 824163,.inl 823779,.inl 934803,.inl 234723,.inl 187491,.inl 738011]
theorem blockOK0 : Verified frame leaves := verify (hints:=hints0) (by decide +kernel)
theorem allOK : Verified frame leaves := blockOK0
theorem closedFrame : Solved frame := solve allOK (fun v h => @impossible v h)
end EFL13M33Three.FiveBoard.C35
