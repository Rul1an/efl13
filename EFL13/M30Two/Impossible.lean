module
public import EFL13.M30Two.Complement
@[expose] public section
namespace EFLM30Two
open EFLM22Eleven EFL13Geometry EFL13Completion
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def impossibleSkel : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 30, 480]
private def noCover : Tree := (.split 21 [(1282, (.split 34 [(2308, (.split 47 [(4360, (.split 60 []))])),(4356, (.split 47 [(2312, (.split 60 []))]))])),(2306, (.split 34 [(1284, (.split 47 [(4360, (.split 60 []))])),(4356, (.split 47 [(1288, (.split 60 []))]))])),(4354, (.split 34 [(1284, (.split 47 [(2312, (.split 60 []))])),(2308, (.split 47 [(1288, (.split 60 []))]))]))])
private theorem replay : check [] 21 noCover pool (initial impossibleSkel) 0 [] = true := by decide +kernel
theorem impossible {Q : Family} (g : EFLLeeg15.Lineair Q)
    (fixed : Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk impossibleSkel) : False := by
  obtain ⟨w,hw,_⟩ := check_sound replay (fun _ ht => triple_available g.size ht) (triple_cover g fixed)
  simp at hw
end EFLM30Two
