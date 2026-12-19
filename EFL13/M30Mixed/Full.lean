module
public import EFL13.M30Mixed.Roots
public import EFL13.M30Mixed.Paint000
public import EFL13.M30Mixed.Paint024
public import EFL13.M30Mixed.Paint048
public import EFL13.M30Mixed.Paint072
public import EFL13.M30Mixed.Paint096
public import EFL13.M30Mixed.Paint120
public import EFL13.M30Mixed.Paint144
public import EFL13.M30Mixed.Paint168
public import EFL13.M30Mixed.Paint192
public import EFL13.M30Mixed.Paint216
public import EFL13.M30Mixed.Paint240
public import EFL13.M30Mixed.Paint264
public import EFL13.M30Mixed.Paint288
public import EFL13.M30Mixed.Paint312
public import EFL13.M30Mixed.Paint336
public import EFL13.M30Mixed.Paint360
public import EFL13.M30Mixed.Paint384
public import EFL13.M30Mixed.Paint408
public import EFL13.M30Mixed.Paint432
public import EFL13.M30Mixed.Paint456
public import EFL13.M30Mixed.Paint480
public import EFL13.M30Mixed.Paint504
public import EFL13.M30Mixed.Paint528
public import EFL13.M30Mixed.Paint552
public import EFL13.M30Mixed.Paint576
public import EFL13.M30Mixed.Paint600
public import EFL13.M30Mixed.Paint624
public import EFL13.M30Mixed.Paint648
public import EFL13.M30Mixed.Paint672
public import EFL13.M30Mixed.Paint696
public import EFL13.M30Mixed.Paint720
public import EFL13.M30Mixed.Paint744
public import EFL13.M30Mixed.Paint768
public import EFL13.M30Mixed.Paint792
public import EFL13.M30Mixed.Paint816
@[expose] public section
namespace EFLM30Mixed
open EFL13Geometry
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem all_painted : ∀ es ∈ atlas.toList, GraphSol (EFLRestColours.rawFamily es) := by
  have eq : atlas.toList = ([Paint000.sources,Paint024.sources,Paint048.sources,Paint072.sources,Paint096.sources,Paint120.sources,Paint144.sources,Paint168.sources,Paint192.sources,Paint216.sources,Paint240.sources,Paint264.sources,Paint288.sources,Paint312.sources,Paint336.sources,Paint360.sources,Paint384.sources,Paint408.sources,Paint432.sources,Paint456.sources,Paint480.sources,Paint504.sources,Paint528.sources,Paint552.sources,Paint576.sources,Paint600.sources,Paint624.sources,Paint648.sources,Paint672.sources,Paint696.sources,Paint720.sources,Paint744.sources,Paint768.sources,Paint792.sources,Paint816.sources] : List (List (List Nat))).flatten := by decide +kernel
  rw [eq]; intro es mem
  obtain ⟨s,hs,h⟩ := List.mem_flatten.mp mem
  have all : ∀ s ∈ [Paint000.sources,Paint024.sources,Paint048.sources,Paint072.sources,Paint096.sources,Paint120.sources,Paint144.sources,Paint168.sources,Paint192.sources,Paint216.sources,Paint240.sources,Paint264.sources,Paint288.sources,Paint312.sources,Paint336.sources,Paint360.sources,Paint384.sources,Paint408.sources,Paint432.sources,Paint456.sources,Paint480.sources,Paint504.sources,Paint528.sources,Paint552.sources,Paint576.sources,Paint600.sources,Paint624.sources,Paint648.sources,Paint672.sources,Paint696.sources,Paint720.sources,Paint744.sources,Paint768.sources,Paint792.sources,Paint816.sources], ∀ e ∈ s, GraphSol (EFLRestColours.rawFamily e) := by
    apply EFLM36Census.mem_every
    exact ⟨Paint000.paint,Paint024.paint,Paint048.paint,Paint072.paint,Paint096.paint,Paint120.paint,Paint144.paint,Paint168.paint,Paint192.paint,Paint216.paint,Paint240.paint,Paint264.paint,Paint288.paint,Paint312.paint,Paint336.paint,Paint360.paint,Paint384.paint,Paint408.paint,Paint432.paint,Paint456.paint,Paint480.paint,Paint504.paint,Paint528.paint,Paint552.paint,Paint576.paint,Paint600.paint,Paint624.paint,Paint648.paint,Paint672.paint,Paint696.paint,Paint720.paint,Paint744.paint,Paint768.paint,Paint792.paint,Paint816.paint,True.intro⟩
  exact all s hs es h
theorem mixed_profile (Q : Family) (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (q1 : count Q 4 = 1) (f1 : count Q 5 = 1) (p11 : count Q 2 = 11) (few : count Q 3 ≤ 18) :
    EFL13Completion.Colorable Q := profile matrices all_painted Q g cap q1 f1 p11 few
end EFLM30Mixed
