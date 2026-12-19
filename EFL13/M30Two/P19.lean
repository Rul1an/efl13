module
public import EFL13.M30Two.Reserve
public import EFL13.M30Two.Transport
@[expose] public section
namespace EFLM30Two.P19
open EFLM30Two.Reserve EFL13Geometry EFL13Completion EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def k0 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 60, 960]
private def plan0 : Plan := ⟨960,1085,[60, 1025],[(0,7),(1,8),(2,9),(3,10),(1,10),(4,10),(5,10),(6,10)]⟩
theorem c0 : EFLM30Two.Reserve.Sol k0 := by
  intro Q g sk few; exact Plan.sound g sk few plan0 (by decide +kernel)
def k1 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 92, 928]
private def plan1 : Plan := ⟨928,1117,[92, 1025],[(0,7),(1,8),(2,9),(3,10),(1,10),(4,10),(5,10),(6,10)]⟩
theorem c1 : EFLM30Two.Reserve.Sol k1 := by
  intro Q g sk few; exact Plan.sound g sk few plan1 (by decide +kernel)
def k2 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 156, 864]
private def plan2 : Plan := ⟨864,1181,[156, 1025],[(0,7),(1,8),(2,9),(3,10),(1,10),(4,10),(5,10),(6,10)]⟩
theorem c2 : EFLM30Two.Reserve.Sol k2 := by
  intro Q g sk few; exact Plan.sound g sk few plan2 (by decide +kernel)
def k3 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 284, 736]
private def plan3 : Plan := ⟨736,1309,[284, 1025],[(0,7),(1,8),(2,9),(3,10),(1,10),(4,10),(5,10),(6,10)]⟩
theorem c3 : EFLM30Two.Reserve.Sol k3 := by
  intro Q g sk few; exact Plan.sound g sk few plan3 (by decide +kernel)
def k4 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 108, 912]
private def plan4 : Plan := ⟨912,1133,[108, 1025],[(0,7),(1,8),(2,9),(3,10),(1,10),(4,10),(5,10),(6,10)]⟩
theorem c4 : EFLM30Two.Reserve.Sol k4 := by
  intro Q g sk few; exact Plan.sound g sk few plan4 (by decide +kernel)
def k5 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 172, 848]
private def plan5 : Plan := ⟨848,1197,[172, 1025],[(0,7),(1,8),(2,9),(3,10),(1,10),(4,10),(5,10),(6,10)]⟩
theorem c5 : EFLM30Two.Reserve.Sol k5 := by
  intro Q g sk few; exact Plan.sound g sk few plan5 (by decide +kernel)
def k6 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 300, 720]
private def plan6 : Plan := ⟨720,1325,[300, 1025],[(0,7),(1,8),(2,9),(3,10),(1,10),(4,10),(5,10),(6,10)]⟩
theorem c6 : EFLM30Two.Reserve.Sol k6 := by
  intro Q g sk few; exact Plan.sound g sk few plan6 (by decide +kernel)
def k7 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 204, 816]
private def plan7 : Plan := ⟨816,1229,[204, 1025],[(0,7),(1,8),(2,9),(3,10),(1,10),(4,10),(5,10),(6,10)]⟩
theorem c7 : EFLM30Two.Reserve.Sol k7 := by
  intro Q g sk few; exact Plan.sound g sk few plan7 (by decide +kernel)
def k8 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 332, 688]
private def plan8 : Plan := ⟨688,1357,[332, 1025],[(0,7),(1,8),(2,9),(3,10),(1,10),(4,10),(5,10),(6,10)]⟩
theorem c8 : EFLM30Two.Reserve.Sol k8 := by
  intro Q g sk few; exact Plan.sound g sk few plan8 (by decide +kernel)
def k9 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 396, 624]
private def plan9 : Plan := ⟨624,1421,[396, 1025],[(0,7),(1,8),(2,9),(3,10),(1,10),(4,10),(5,10),(6,10)]⟩
theorem c9 : EFLM30Two.Reserve.Sol k9 := by
  intro Q g sk few; exact Plan.sound g sk few plan9 (by decide +kernel)
def k10 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 116, 904]
private def plan10 : Plan := ⟨904,1141,[116, 1025],[(0,7),(1,8),(2,9),(4,10),(1,10),(3,10),(5,10),(6,10)]⟩
theorem c10 : EFLM30Two.Reserve.Sol k10 := by
  intro Q g sk few; exact Plan.sound g sk few plan10 (by decide +kernel)
def k11 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 180, 840]
private def plan11 : Plan := ⟨840,1205,[180, 1025],[(0,7),(1,8),(2,9),(4,10),(1,10),(3,10),(5,10),(6,10)]⟩
theorem c11 : EFLM30Two.Reserve.Sol k11 := by
  intro Q g sk few; exact Plan.sound g sk few plan11 (by decide +kernel)
def k12 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 308, 712]
private def plan12 : Plan := ⟨712,1333,[308, 1025],[(0,7),(1,8),(2,9),(4,10),(1,10),(3,10),(5,10),(6,10)]⟩
theorem c12 : EFLM30Two.Reserve.Sol k12 := by
  intro Q g sk few; exact Plan.sound g sk few plan12 (by decide +kernel)
def k13 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 212, 808]
private def plan13 : Plan := ⟨808,1237,[212, 1025],[(0,7),(1,8),(2,9),(4,10),(1,10),(3,10),(5,10),(6,10)]⟩
theorem c13 : EFLM30Two.Reserve.Sol k13 := by
  intro Q g sk few; exact Plan.sound g sk few plan13 (by decide +kernel)
def k14 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 340, 680]
private def plan14 : Plan := ⟨680,1365,[340, 1025],[(0,7),(1,8),(2,9),(4,10),(1,10),(3,10),(5,10),(6,10)]⟩
theorem c14 : EFLM30Two.Reserve.Sol k14 := by
  intro Q g sk few; exact Plan.sound g sk few plan14 (by decide +kernel)
def k15 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 404, 616]
private def plan15 : Plan := ⟨616,1429,[404, 1025],[(0,7),(1,8),(2,9),(4,10),(1,10),(3,10),(5,10),(6,10)]⟩
theorem c15 : EFLM30Two.Reserve.Sol k15 := by
  intro Q g sk few; exact Plan.sound g sk few plan15 (by decide +kernel)
def k16 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 228, 792]
private def plan16 : Plan := ⟨792,1253,[228, 1025],[(0,7),(1,8),(2,9),(5,10),(1,10),(3,10),(4,10),(6,10)]⟩
theorem c16 : EFLM30Two.Reserve.Sol k16 := by
  intro Q g sk few; exact Plan.sound g sk few plan16 (by decide +kernel)
def k17 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 356, 664]
private def plan17 : Plan := ⟨664,1381,[356, 1025],[(0,7),(1,8),(2,9),(5,10),(1,10),(3,10),(4,10),(6,10)]⟩
theorem c17 : EFLM30Two.Reserve.Sol k17 := by
  intro Q g sk few; exact Plan.sound g sk few plan17 (by decide +kernel)
def k18 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 420, 600]
private def plan18 : Plan := ⟨600,1445,[420, 1025],[(0,7),(1,8),(2,9),(5,10),(1,10),(3,10),(4,10),(6,10)]⟩
theorem c18 : EFLM30Two.Reserve.Sol k18 := by
  intro Q g sk few; exact Plan.sound g sk few plan18 (by decide +kernel)
def k19 : List Nat := [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088, 452, 568]
private def plan19 : Plan := ⟨568,1477,[452, 1025],[(0,7),(1,8),(2,9),(6,10),(1,10),(3,10),(4,10),(5,10)]⟩
theorem c19 : EFLM30Two.Reserve.Sol k19 := by
  intro Q g sk few; exact Plan.sound g sk few plan19 (by decide +kernel)
def models : List (List Nat) := [k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12,k13,k14,k15,k16,k17,k18,k19]
theorem all_models : ∀ k ∈ models, EFLM30Two.Reserve.Sol k := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,True.intro⟩
end EFLM30Two.P19
