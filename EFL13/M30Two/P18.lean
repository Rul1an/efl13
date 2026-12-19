module
public import EFL13.M30Two.Reserve
public import EFL13.M30Two.Transport
@[expose] public section
namespace EFLM30Two.P18
open EFLM30Two.Reserve EFL13Geometry EFL13Completion EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def k0 : List Nat := [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152, 29, 480]
private def plan0 : Plan := ⟨480,1055,[29, 1026],[(0,8),(1,9),(2,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c0 : EFLM30Two.Reserve.Sol k0 := by
  intro Q g sk few; exact Plan.sound g sk few plan0 (by decide +kernel)
def k1 : List Nat := [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152, 45, 464]
private def plan1 : Plan := ⟨464,1071,[45, 1026],[(0,8),(1,9),(2,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c1 : EFLM30Two.Reserve.Sol k1 := by
  intro Q g sk few; exact Plan.sound g sk few plan1 (by decide +kernel)
def k2 : List Nat := [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152, 77, 432]
private def plan2 : Plan := ⟨432,1103,[77, 1026],[(0,8),(1,9),(2,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c2 : EFLM30Two.Reserve.Sol k2 := by
  intro Q g sk few; exact Plan.sound g sk few plan2 (by decide +kernel)
def k3 : List Nat := [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152, 141, 368]
private def plan3 : Plan := ⟨368,1167,[141, 1026],[(0,8),(1,9),(2,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c3 : EFLM30Two.Reserve.Sol k3 := by
  intro Q g sk few; exact Plan.sound g sk few plan3 (by decide +kernel)
def k4 : List Nat := [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152, 53, 456]
private def plan4 : Plan := ⟨456,1079,[53, 1026],[(0,8),(1,9),(2,9),(4,10),(3,10),(5,10),(6,10),(7,10)]⟩
theorem c4 : EFLM30Two.Reserve.Sol k4 := by
  intro Q g sk few; exact Plan.sound g sk few plan4 (by decide +kernel)
def k5 : List Nat := [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152, 85, 424]
private def plan5 : Plan := ⟨424,1111,[85, 1026],[(0,8),(1,9),(2,9),(4,10),(3,10),(5,10),(6,10),(7,10)]⟩
theorem c5 : EFLM30Two.Reserve.Sol k5 := by
  intro Q g sk few; exact Plan.sound g sk few plan5 (by decide +kernel)
def k6 : List Nat := [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152, 149, 360]
private def plan6 : Plan := ⟨360,1175,[149, 1026],[(0,8),(1,9),(2,9),(4,10),(3,10),(5,10),(6,10),(7,10)]⟩
theorem c6 : EFLM30Two.Reserve.Sol k6 := by
  intro Q g sk few; exact Plan.sound g sk few plan6 (by decide +kernel)
def k7 : List Nat := [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152, 101, 408]
private def plan7 : Plan := ⟨408,1127,[101, 1026],[(0,8),(1,9),(2,9),(5,10),(3,10),(4,10),(6,10),(7,10)]⟩
theorem c7 : EFLM30Two.Reserve.Sol k7 := by
  intro Q g sk few; exact Plan.sound g sk few plan7 (by decide +kernel)
def k8 : List Nat := [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152, 165, 344]
private def plan8 : Plan := ⟨344,1191,[165, 1026],[(0,8),(1,9),(2,9),(5,10),(3,10),(4,10),(6,10),(7,10)]⟩
theorem c8 : EFLM30Two.Reserve.Sol k8 := by
  intro Q g sk few; exact Plan.sound g sk few plan8 (by decide +kernel)
def k9 : List Nat := [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152, 197, 312]
private def plan9 : Plan := ⟨312,1223,[197, 1026],[(0,8),(1,9),(2,9),(6,10),(3,10),(4,10),(5,10),(7,10)]⟩
theorem c9 : EFLM30Two.Reserve.Sol k9 := by
  intro Q g sk few; exact Plan.sound g sk few plan9 (by decide +kernel)
def k10 : List Nat := [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152, 57, 452]
private def plan10 : Plan := ⟨452,1083,[57, 1026],[(0,8),(1,9),(2,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c10 : EFLM30Two.Reserve.Sol k10 := by
  intro Q g sk few; exact Plan.sound g sk few plan10 (by decide +kernel)
def k11 : List Nat := [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152, 89, 420]
private def plan11 : Plan := ⟨420,1115,[89, 1026],[(0,8),(1,9),(2,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c11 : EFLM30Two.Reserve.Sol k11 := by
  intro Q g sk few; exact Plan.sound g sk few plan11 (by decide +kernel)
def k12 : List Nat := [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152, 153, 356]
private def plan12 : Plan := ⟨356,1179,[153, 1026],[(0,8),(1,9),(2,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c12 : EFLM30Two.Reserve.Sol k12 := by
  intro Q g sk few; exact Plan.sound g sk few plan12 (by decide +kernel)
def k13 : List Nat := [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152, 105, 404]
private def plan13 : Plan := ⟨404,1131,[105, 1026],[(0,8),(1,9),(2,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c13 : EFLM30Two.Reserve.Sol k13 := by
  intro Q g sk few; exact Plan.sound g sk few plan13 (by decide +kernel)
def k14 : List Nat := [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152, 169, 340]
private def plan14 : Plan := ⟨340,1195,[169, 1026],[(0,8),(1,9),(2,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c14 : EFLM30Two.Reserve.Sol k14 := by
  intro Q g sk few; exact Plan.sound g sk few plan14 (by decide +kernel)
def k15 : List Nat := [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152, 201, 308]
private def plan15 : Plan := ⟨308,1227,[201, 1026],[(0,8),(1,9),(2,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c15 : EFLM30Two.Reserve.Sol k15 := by
  intro Q g sk few; exact Plan.sound g sk few plan15 (by decide +kernel)
def k16 : List Nat := [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152, 113, 396]
private def plan16 : Plan := ⟨396,1139,[113, 1026],[(0,8),(1,9),(2,9),(4,10),(3,10),(5,10),(6,10),(7,10)]⟩
theorem c16 : EFLM30Two.Reserve.Sol k16 := by
  intro Q g sk few; exact Plan.sound g sk few plan16 (by decide +kernel)
def k17 : List Nat := [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152, 177, 332]
private def plan17 : Plan := ⟨332,1203,[177, 1026],[(0,8),(1,9),(2,9),(4,10),(3,10),(5,10),(6,10),(7,10)]⟩
theorem c17 : EFLM30Two.Reserve.Sol k17 := by
  intro Q g sk few; exact Plan.sound g sk few plan17 (by decide +kernel)
def k18 : List Nat := [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152, 209, 300]
private def plan18 : Plan := ⟨300,1235,[209, 1026],[(0,8),(1,9),(2,9),(4,10),(3,10),(5,10),(6,10),(7,10)]⟩
theorem c18 : EFLM30Two.Reserve.Sol k18 := by
  intro Q g sk few; exact Plan.sound g sk few plan18 (by decide +kernel)
def k19 : List Nat := [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152, 225, 284]
private def plan19 : Plan := ⟨284,1251,[225, 1026],[(0,8),(1,9),(2,9),(5,10),(3,10),(4,10),(6,10),(7,10)]⟩
theorem c19 : EFLM30Two.Reserve.Sol k19 := by
  intro Q g sk few; exact Plan.sound g sk few plan19 (by decide +kernel)
def models : List (List Nat) := [k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12,k13,k14,k15,k16,k17,k18,k19]
theorem all_models : ∀ k ∈ models, EFLM30Two.Reserve.Sol k := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,True.intro⟩
end EFLM30Two.P18
