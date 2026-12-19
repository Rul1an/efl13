module
public import EFL13.M30Two.Reserve
public import EFL13.M30Two.Transport
@[expose] public section
namespace EFLM30Two.P20
open EFLM30Two.Reserve EFL13Geometry EFL13Completion EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def k0 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 30, 864]
private def plan0 : Plan := ⟨864,1055,[30, 1025],[(0,7),(1,8),(2,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c0 : EFLM30Two.Reserve.Sol k0 := by
  intro Q g sk few; exact Plan.sound g sk few plan0 (by decide +kernel)
def k1 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 46, 848]
private def plan1 : Plan := ⟨848,1071,[46, 1025],[(0,7),(1,8),(2,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c1 : EFLM30Two.Reserve.Sol k1 := by
  intro Q g sk few; exact Plan.sound g sk few plan1 (by decide +kernel)
def k2 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 78, 816]
private def plan2 : Plan := ⟨816,1103,[78, 1025],[(0,7),(1,8),(2,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c2 : EFLM30Two.Reserve.Sol k2 := by
  intro Q g sk few; exact Plan.sound g sk few plan2 (by decide +kernel)
def k3 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 54, 840]
private def plan3 : Plan := ⟨840,1079,[54, 1025],[(0,7),(1,8),(2,9),(4,10),(3,10),(5,10),(6,10),(7,10)]⟩
theorem c3 : EFLM30Two.Reserve.Sol k3 := by
  intro Q g sk few; exact Plan.sound g sk few plan3 (by decide +kernel)
def k4 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 86, 808]
private def plan4 : Plan := ⟨808,1111,[86, 1025],[(0,7),(1,8),(2,9),(4,10),(3,10),(5,10),(6,10),(7,10)]⟩
theorem c4 : EFLM30Two.Reserve.Sol k4 := by
  intro Q g sk few; exact Plan.sound g sk few plan4 (by decide +kernel)
def k5 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 102, 792]
private def plan5 : Plan := ⟨792,1127,[102, 1025],[(0,7),(1,8),(2,9),(5,10),(3,10),(4,10),(6,10),(7,10)]⟩
theorem c5 : EFLM30Two.Reserve.Sol k5 := by
  intro Q g sk few; exact Plan.sound g sk few plan5 (by decide +kernel)
def k6 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 538, 356]
private def plan6 : Plan := ⟨356,1563,[538, 1025],[(0,7),(1,8),(2,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c6 : EFLM30Two.Reserve.Sol k6 := by
  intro Q g sk few; exact Plan.sound g sk few plan6 (by decide +kernel)
def k7 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 554, 340]
private def plan7 : Plan := ⟨340,1579,[554, 1025],[(0,7),(1,8),(2,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c7 : EFLM30Two.Reserve.Sol k7 := by
  intro Q g sk few; exact Plan.sound g sk few plan7 (by decide +kernel)
def k8 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 586, 308]
private def plan8 : Plan := ⟨308,1611,[586, 1025],[(0,7),(1,8),(2,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c8 : EFLM30Two.Reserve.Sol k8 := by
  intro Q g sk few; exact Plan.sound g sk few plan8 (by decide +kernel)
def k9 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 562, 332]
private def plan9 : Plan := ⟨332,1587,[562, 1025],[(0,7),(1,8),(2,9),(4,10),(3,10),(5,10),(6,10),(7,10)]⟩
theorem c9 : EFLM30Two.Reserve.Sol k9 := by
  intro Q g sk few; exact Plan.sound g sk few plan9 (by decide +kernel)
def k10 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 594, 300]
private def plan10 : Plan := ⟨300,1619,[594, 1025],[(0,7),(1,8),(2,9),(4,10),(3,10),(5,10),(6,10),(7,10)]⟩
theorem c10 : EFLM30Two.Reserve.Sol k10 := by
  intro Q g sk few; exact Plan.sound g sk few plan10 (by decide +kernel)
def k11 : List Nat := [129, 258, 516, 1025, 1032, 1040, 1056, 1088, 1152, 610, 284]
private def plan11 : Plan := ⟨284,1635,[610, 1025],[(0,7),(1,8),(2,9),(5,10),(3,10),(4,10),(6,10),(7,10)]⟩
theorem c11 : EFLM30Two.Reserve.Sol k11 := by
  intro Q g sk few; exact Plan.sound g sk few plan11 (by decide +kernel)
def models : List (List Nat) := [k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11]
theorem all_models : ∀ k ∈ models, EFLM30Two.Reserve.Sol k := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,True.intro⟩
end EFLM30Two.P20
