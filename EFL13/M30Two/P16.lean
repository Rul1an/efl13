module
public import EFL13.M30Two.Reserve
public import EFL13.M30Two.Transport
@[expose] public section
namespace EFLM30Two.P16
open EFLM30Two.Reserve EFL13Geometry EFL13Completion EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def k0 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 30, 480]
private def plan0 : Plan := ⟨30,1508,[480, 1028],[(0,8),(0,9),(1,9),(5,10),(3,10),(4,10),(6,10),(7,10)]⟩
theorem c0 : EFLM30Two.Reserve.Sol k0 := by
  intro Q g sk few; exact Plan.sound g sk few plan0 (by decide +kernel)
def k1 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 46, 464]
private def plan1 : Plan := ⟨46,1492,[464, 1028],[(0,8),(0,9),(1,9),(4,10),(3,10),(5,10),(6,10),(7,10)]⟩
theorem c1 : EFLM30Two.Reserve.Sol k1 := by
  intro Q g sk few; exact Plan.sound g sk few plan1 (by decide +kernel)
def k2 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 78, 432]
private def plan2 : Plan := ⟨78,1460,[432, 1028],[(0,8),(0,9),(1,9),(4,10),(3,10),(5,10),(6,10),(7,10)]⟩
theorem c2 : EFLM30Two.Reserve.Sol k2 := by
  intro Q g sk few; exact Plan.sound g sk few plan2 (by decide +kernel)
def k3 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 142, 368]
private def plan3 : Plan := ⟨142,1396,[368, 1028],[(0,8),(0,9),(1,9),(4,10),(3,10),(5,10),(6,10),(7,10)]⟩
theorem c3 : EFLM30Two.Reserve.Sol k3 := by
  intro Q g sk few; exact Plan.sound g sk few plan3 (by decide +kernel)
def k4 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 270, 240]
private def plan4 : Plan := ⟨270,1268,[240, 1028],[(0,8),(0,9),(1,9),(4,10),(3,10),(5,10),(6,10),(7,10)]⟩
theorem c4 : EFLM30Two.Reserve.Sol k4 := by
  intro Q g sk few; exact Plan.sound g sk few plan4 (by decide +kernel)
def k5 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 54, 456]
private def plan5 : Plan := ⟨54,1484,[456, 1028],[(0,8),(0,9),(1,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c5 : EFLM30Two.Reserve.Sol k5 := by
  intro Q g sk few; exact Plan.sound g sk few plan5 (by decide +kernel)
def k6 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 86, 424]
private def plan6 : Plan := ⟨86,1452,[424, 1028],[(0,8),(0,9),(1,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c6 : EFLM30Two.Reserve.Sol k6 := by
  intro Q g sk few; exact Plan.sound g sk few plan6 (by decide +kernel)
def k7 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 150, 360]
private def plan7 : Plan := ⟨150,1388,[360, 1028],[(0,8),(0,9),(1,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c7 : EFLM30Two.Reserve.Sol k7 := by
  intro Q g sk few; exact Plan.sound g sk few plan7 (by decide +kernel)
def k8 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 278, 232]
private def plan8 : Plan := ⟨278,1260,[232, 1028],[(0,8),(0,9),(1,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c8 : EFLM30Two.Reserve.Sol k8 := by
  intro Q g sk few; exact Plan.sound g sk few plan8 (by decide +kernel)
def k9 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 102, 408]
private def plan9 : Plan := ⟨102,1436,[408, 1028],[(0,8),(0,9),(1,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c9 : EFLM30Two.Reserve.Sol k9 := by
  intro Q g sk few; exact Plan.sound g sk few plan9 (by decide +kernel)
def k10 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 166, 344]
private def plan10 : Plan := ⟨166,1372,[344, 1028],[(0,8),(0,9),(1,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c10 : EFLM30Two.Reserve.Sol k10 := by
  intro Q g sk few; exact Plan.sound g sk few plan10 (by decide +kernel)
def k11 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 294, 216]
private def plan11 : Plan := ⟨294,1244,[216, 1028],[(0,8),(0,9),(1,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c11 : EFLM30Two.Reserve.Sol k11 := by
  intro Q g sk few; exact Plan.sound g sk few plan11 (by decide +kernel)
def k12 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 198, 312]
private def plan12 : Plan := ⟨198,1340,[312, 1028],[(0,8),(0,9),(1,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c12 : EFLM30Two.Reserve.Sol k12 := by
  intro Q g sk few; exact Plan.sound g sk few plan12 (by decide +kernel)
def k13 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 326, 184]
private def plan13 : Plan := ⟨326,1212,[184, 1028],[(0,8),(0,9),(1,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c13 : EFLM30Two.Reserve.Sol k13 := by
  intro Q g sk few; exact Plan.sound g sk few plan13 (by decide +kernel)
def k14 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 390, 120]
private def plan14 : Plan := ⟨390,1148,[120, 1028],[(0,8),(0,9),(1,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c14 : EFLM30Two.Reserve.Sol k14 := by
  intro Q g sk few; exact Plan.sound g sk few plan14 (by decide +kernel)
def k15 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 58, 452]
private def plan15 : Plan := ⟨452,1086,[58, 1028],[(0,8),(0,9),(1,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c15 : EFLM30Two.Reserve.Sol k15 := by
  intro Q g sk few; exact Plan.sound g sk few plan15 (by decide +kernel)
def k16 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 90, 420]
private def plan16 : Plan := ⟨420,1118,[90, 1028],[(0,8),(0,9),(1,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c16 : EFLM30Two.Reserve.Sol k16 := by
  intro Q g sk few; exact Plan.sound g sk few plan16 (by decide +kernel)
def k17 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 154, 356]
private def plan17 : Plan := ⟨356,1182,[154, 1028],[(0,8),(0,9),(1,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c17 : EFLM30Two.Reserve.Sol k17 := by
  intro Q g sk few; exact Plan.sound g sk few plan17 (by decide +kernel)
def k18 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 282, 228]
private def plan18 : Plan := ⟨228,1310,[282, 1028],[(0,8),(0,9),(1,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c18 : EFLM30Two.Reserve.Sol k18 := by
  intro Q g sk few; exact Plan.sound g sk few plan18 (by decide +kernel)
def k19 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 106, 404]
private def plan19 : Plan := ⟨404,1134,[106, 1028],[(0,8),(0,9),(1,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c19 : EFLM30Two.Reserve.Sol k19 := by
  intro Q g sk few; exact Plan.sound g sk few plan19 (by decide +kernel)
def k20 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 170, 340]
private def plan20 : Plan := ⟨340,1198,[170, 1028],[(0,8),(0,9),(1,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c20 : EFLM30Two.Reserve.Sol k20 := by
  intro Q g sk few; exact Plan.sound g sk few plan20 (by decide +kernel)
def k21 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 298, 212]
private def plan21 : Plan := ⟨212,1326,[298, 1028],[(0,8),(0,9),(1,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c21 : EFLM30Two.Reserve.Sol k21 := by
  intro Q g sk few; exact Plan.sound g sk few plan21 (by decide +kernel)
def k22 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 202, 308]
private def plan22 : Plan := ⟨308,1230,[202, 1028],[(0,8),(0,9),(1,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c22 : EFLM30Two.Reserve.Sol k22 := by
  intro Q g sk few; exact Plan.sound g sk few plan22 (by decide +kernel)
def k23 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 330, 180]
private def plan23 : Plan := ⟨180,1358,[330, 1028],[(0,8),(0,9),(1,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c23 : EFLM30Two.Reserve.Sol k23 := by
  intro Q g sk few; exact Plan.sound g sk few plan23 (by decide +kernel)
def k24 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 394, 116]
private def plan24 : Plan := ⟨116,1422,[394, 1028],[(0,8),(0,9),(1,9),(3,10),(4,10),(5,10),(6,10),(7,10)]⟩
theorem c24 : EFLM30Two.Reserve.Sol k24 := by
  intro Q g sk few; exact Plan.sound g sk few plan24 (by decide +kernel)
def k25 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 114, 396]
private def plan25 : Plan := ⟨396,1142,[114, 1028],[(0,8),(0,9),(1,9),(4,10),(3,10),(5,10),(6,10),(7,10)]⟩
theorem c25 : EFLM30Two.Reserve.Sol k25 := by
  intro Q g sk few; exact Plan.sound g sk few plan25 (by decide +kernel)
def k26 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 178, 332]
private def plan26 : Plan := ⟨332,1206,[178, 1028],[(0,8),(0,9),(1,9),(4,10),(3,10),(5,10),(6,10),(7,10)]⟩
theorem c26 : EFLM30Two.Reserve.Sol k26 := by
  intro Q g sk few; exact Plan.sound g sk few plan26 (by decide +kernel)
def k27 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 306, 204]
private def plan27 : Plan := ⟨204,1334,[306, 1028],[(0,8),(0,9),(1,9),(4,10),(3,10),(5,10),(6,10),(7,10)]⟩
theorem c27 : EFLM30Two.Reserve.Sol k27 := by
  intro Q g sk few; exact Plan.sound g sk few plan27 (by decide +kernel)
def k28 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 210, 300]
private def plan28 : Plan := ⟨300,1238,[210, 1028],[(0,8),(0,9),(1,9),(4,10),(3,10),(5,10),(6,10),(7,10)]⟩
theorem c28 : EFLM30Two.Reserve.Sol k28 := by
  intro Q g sk few; exact Plan.sound g sk few plan28 (by decide +kernel)
def k29 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 338, 172]
private def plan29 : Plan := ⟨172,1366,[338, 1028],[(0,8),(0,9),(1,9),(4,10),(3,10),(5,10),(6,10),(7,10)]⟩
theorem c29 : EFLM30Two.Reserve.Sol k29 := by
  intro Q g sk few; exact Plan.sound g sk few plan29 (by decide +kernel)
def k30 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 402, 108]
private def plan30 : Plan := ⟨108,1430,[402, 1028],[(0,8),(0,9),(1,9),(4,10),(3,10),(5,10),(6,10),(7,10)]⟩
theorem c30 : EFLM30Two.Reserve.Sol k30 := by
  intro Q g sk few; exact Plan.sound g sk few plan30 (by decide +kernel)
def k31 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 226, 284]
private def plan31 : Plan := ⟨284,1254,[226, 1028],[(0,8),(0,9),(1,9),(5,10),(3,10),(4,10),(6,10),(7,10)]⟩
theorem c31 : EFLM30Two.Reserve.Sol k31 := by
  intro Q g sk few; exact Plan.sound g sk few plan31 (by decide +kernel)
def k32 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 354, 156]
private def plan32 : Plan := ⟨156,1382,[354, 1028],[(0,8),(0,9),(1,9),(5,10),(3,10),(4,10),(6,10),(7,10)]⟩
theorem c32 : EFLM30Two.Reserve.Sol k32 := by
  intro Q g sk few; exact Plan.sound g sk few plan32 (by decide +kernel)
def k33 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 418, 92]
private def plan33 : Plan := ⟨92,1446,[418, 1028],[(0,8),(0,9),(1,9),(5,10),(3,10),(4,10),(6,10),(7,10)]⟩
theorem c33 : EFLM30Two.Reserve.Sol k33 := by
  intro Q g sk few; exact Plan.sound g sk few plan33 (by decide +kernel)
def k34 : List Nat := [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152, 450, 60]
private def plan34 : Plan := ⟨60,1478,[450, 1028],[(0,8),(0,9),(1,9),(6,10),(3,10),(4,10),(5,10),(7,10)]⟩
theorem c34 : EFLM30Two.Reserve.Sol k34 := by
  intro Q g sk few; exact Plan.sound g sk few plan34 (by decide +kernel)
def models : List (List Nat) := [k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12,k13,k14,k15,k16,k17,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27,k28,k29,k30,k31,k32,k33,k34]
theorem all_models : ∀ k ∈ models, EFLM30Two.Reserve.Sol k := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,True.intro⟩
end EFLM30Two.P16
