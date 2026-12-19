module
public import EFL13.M30Two.Reserve
public import EFL13.M30Two.Transport
@[expose] public section
namespace EFLM30Two.P6
open EFLM30Two.Reserve EFL13Geometry EFL13Completion EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def k0 : List Nat := [257, 258, 260, 513, 520, 528, 544, 576, 640, 30, 480]
private def plan0 : Plan := ⟨480,543,[30, 513],[(0,8),(1,8),(2,8),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c0 : EFLM30Two.Reserve.Sol k0 := by
  intro Q g sk few; exact Plan.sound g sk few plan0 (by decide +kernel)
def k1 : List Nat := [257, 258, 260, 513, 520, 528, 544, 576, 640, 46, 464]
private def plan1 : Plan := ⟨464,559,[46, 513],[(0,8),(1,8),(2,8),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c1 : EFLM30Two.Reserve.Sol k1 := by
  intro Q g sk few; exact Plan.sound g sk few plan1 (by decide +kernel)
def k2 : List Nat := [257, 258, 260, 513, 520, 528, 544, 576, 640, 78, 432]
private def plan2 : Plan := ⟨432,591,[78, 513],[(0,8),(1,8),(2,8),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c2 : EFLM30Two.Reserve.Sol k2 := by
  intro Q g sk few; exact Plan.sound g sk few plan2 (by decide +kernel)
def k3 : List Nat := [257, 258, 260, 513, 520, 528, 544, 576, 640, 142, 368]
private def plan3 : Plan := ⟨368,655,[142, 513],[(0,8),(1,8),(2,8),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c3 : EFLM30Two.Reserve.Sol k3 := by
  intro Q g sk few; exact Plan.sound g sk few plan3 (by decide +kernel)
def k4 : List Nat := [257, 258, 260, 513, 520, 528, 544, 576, 640, 54, 456]
private def plan4 : Plan := ⟨456,567,[54, 513],[(0,8),(1,8),(2,8),(4,9),(3,9),(5,9),(6,9),(7,9)]⟩
theorem c4 : EFLM30Two.Reserve.Sol k4 := by
  intro Q g sk few; exact Plan.sound g sk few plan4 (by decide +kernel)
def k5 : List Nat := [257, 258, 260, 513, 520, 528, 544, 576, 640, 86, 424]
private def plan5 : Plan := ⟨424,599,[86, 513],[(0,8),(1,8),(2,8),(4,9),(3,9),(5,9),(6,9),(7,9)]⟩
theorem c5 : EFLM30Two.Reserve.Sol k5 := by
  intro Q g sk few; exact Plan.sound g sk few plan5 (by decide +kernel)
def k6 : List Nat := [257, 258, 260, 513, 520, 528, 544, 576, 640, 150, 360]
private def plan6 : Plan := ⟨360,663,[150, 513],[(0,8),(1,8),(2,8),(4,9),(3,9),(5,9),(6,9),(7,9)]⟩
theorem c6 : EFLM30Two.Reserve.Sol k6 := by
  intro Q g sk few; exact Plan.sound g sk few plan6 (by decide +kernel)
def k7 : List Nat := [257, 258, 260, 513, 520, 528, 544, 576, 640, 102, 408]
private def plan7 : Plan := ⟨408,615,[102, 513],[(0,8),(1,8),(2,8),(5,9),(3,9),(4,9),(6,9),(7,9)]⟩
theorem c7 : EFLM30Two.Reserve.Sol k7 := by
  intro Q g sk few; exact Plan.sound g sk few plan7 (by decide +kernel)
def k8 : List Nat := [257, 258, 260, 513, 520, 528, 544, 576, 640, 166, 344]
private def plan8 : Plan := ⟨344,679,[166, 513],[(0,8),(1,8),(2,8),(5,9),(3,9),(4,9),(6,9),(7,9)]⟩
theorem c8 : EFLM30Two.Reserve.Sol k8 := by
  intro Q g sk few; exact Plan.sound g sk few plan8 (by decide +kernel)
def k9 : List Nat := [257, 258, 260, 513, 520, 528, 544, 576, 640, 198, 312]
private def plan9 : Plan := ⟨312,711,[198, 513],[(0,8),(1,8),(2,8),(6,9),(3,9),(4,9),(5,9),(7,9)]⟩
theorem c9 : EFLM30Two.Reserve.Sol k9 := by
  intro Q g sk few; exact Plan.sound g sk few plan9 (by decide +kernel)
def models : List (List Nat) := [k0,k1,k2,k3,k4,k5,k6,k7,k8,k9]
theorem all_models : ∀ k ∈ models, EFLM30Two.Reserve.Sol k := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,True.intro⟩
end EFLM30Two.P6
