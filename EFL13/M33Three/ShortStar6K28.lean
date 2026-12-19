module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Short6K28
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 332307033608550732299424605139255326
theorem blocked : conflict s6_28 ban = true := by decide +kernel
theorem sizes : (table s6_28).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨219673525124180876644411588822862166884826360410591117153743274009208589383313501834160840964790843949538519137253329524139740844257884142397320721285825691648,11⟩
def b0 : List Entry := [(7,2),(25,0),(98,0),(388,1),(552,1),(1664,0),(10,4),(12,7),(18,1),(20,4),(33,6),(36,8),(48,3),(65,8),(68,9),(72,3),(80,2),(129,5),(130,10),(136,2),(144,9),(160,7),(192,4),(257,3),(258,6),(264,10),(272,5),(288,4),(320,7),(513,4),(514,3),(516,6),(528,8),(576,5),(768,9),(1025,1),(1026,8),(1028,3),(1032,9),(1040,7),(1056,5),(1088,6),(1280,2),(2049,10),(2050,9),(2052,0),(2056,5),(2064,6),(2080,2),(2112,1),(2176,3),(2304,8),(2560,7),(3072,4)]
theorem ready0 : Ready s6_28 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨329510287686269851646984422604628965704792366196058027039156142223490982779210547040201463135238586400113702343141320480155355164555128478731688022181533450240,11⟩
def b1 : List Entry := [(7,2),(25,0),(98,0),(388,1),(552,8),(1664,0),(10,1),(12,5),(18,3),(20,7),(33,3),(36,9),(48,6),(65,1),(68,6),(72,4),(80,2),(129,8),(130,5),(136,6),(144,4),(160,7),(192,3),(257,6),(258,7),(264,3),(272,9),(288,5),(320,8),(513,7),(514,6),(516,4),(528,5),(576,9),(768,2),(1025,5),(1026,8),(1028,3),(1032,9),(1040,1),(1056,2),(1088,7),(1280,4),(2049,4),(2050,9),(2052,10),(2056,7),(2064,8),(2080,1),(2112,5),(2176,2),(2304,0),(2560,3),(3072,6)]
theorem ready1 : Ready s6_28 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨164755143843136194033840777178972745997507924261447748275651886828086085128027737856262871226855294478012573823458484537584803866519959535916633908650453237760,11⟩
def b2 : List Entry := [(7,1),(25,2),(98,0),(388,2),(552,4),(1664,0),(10,8),(12,5),(18,3),(20,10),(33,8),(36,3),(48,1),(65,3),(68,7),(72,9),(80,6),(129,4),(130,7),(136,3),(144,5),(160,10),(192,8),(257,9),(258,4),(264,0),(272,8),(288,6),(320,5),(513,5),(514,6),(516,9),(528,7),(576,1),(768,3),(1025,7),(1026,5),(1028,8),(1032,6),(1040,4),(1056,9),(1088,2),(1280,1),(2049,10),(2050,2),(2052,6),(2056,1),(2064,0),(2080,5),(2112,4),(2176,9),(2304,7),(2560,8),(3072,3)]
theorem ready2 : Ready s6_28 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w3 : Ink := ⟨329510287686270632084122001606087663775794896164839211033700891749255522832613338585368670077050140876299127911631611617123655562186307183820866729889630257152,11⟩
def b3 : List Entry := [(7,2),(25,0),(98,0),(388,1),(552,1),(1664,0),(10,6),(12,8),(18,3),(20,4),(33,5),(36,7),(48,2),(65,7),(68,6),(72,3),(80,5),(129,8),(130,5),(136,7),(144,6),(160,9),(192,4),(257,3),(258,9),(264,4),(272,7),(288,6),(320,8),(513,6),(514,4),(516,5),(528,9),(576,2),(768,10),(1025,9),(1026,7),(1028,3),(1032,5),(1040,8),(1056,4),(1088,1),(1280,2),(2049,4),(2050,8),(2052,0),(2056,2),(2064,1),(2080,3),(2112,9),(2176,10),(2304,5),(2560,7),(3072,6)]
theorem ready3 : Ready s6_28 ban w3 :=
  prepare b3 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2,w3]
theorem ready : ∀ w ∈ books, Ready s6_28 ban w := by
  intro w hw
  simp only [books,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact ready0
  · exact ready1
  · exact ready2
  · exact ready3
def tailPoints : List Nat := [1,2,3,4,5,6,7,8,9,10,11]
def first (y : Nat) := ban.testBit (idx (0,y)) || walk ban books 5 (tailPoints.erase y) [(0,y)]
theorem branch1 : first 1 = true := by decide +kernel
theorem branch2 : first 2 = true := by decide +kernel
theorem branch3 : first 3 = true := by decide +kernel
theorem branch4 : first 4 = true := by decide +kernel
theorem branch5 : first 5 = true := by decide +kernel
theorem branch6 : first 6 = true := by decide +kernel
theorem branch7 : first 7 = true := by decide +kernel
theorem branch8 : first 8 = true := by decide +kernel
theorem branch9 : first 9 = true := by decide +kernel
theorem branch10 : first 10 = true := by decide +kernel
theorem branch11 : first 11 = true := by decide +kernel
theorem colour : Solves s6_28 := by
  apply solve blocked ready
  change walk ban books 6 (0::tailPoints) [] = true
  rw [walk]
  apply List.all_eq_true.mpr
  intro y hy
  change first y = true
  simp only [tailPoints,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch1
  · exact branch2
  · exact branch3
  · exact branch4
  · exact branch5
  · exact branch6
  · exact branch7
  · exact branch8
  · exact branch9
  · exact branch10
  · exact branch11
end EFL13M33Three.Seven.Short6K28
