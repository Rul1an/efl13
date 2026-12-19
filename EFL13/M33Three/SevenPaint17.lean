module
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenData
@[expose] public section
namespace EFL13M33Three.Seven.Case17
open ExtraPalette EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def ban : Nat := 40579674488438947384810240540870
theorem blocked : conflict s7_17 ban = true := by decide +kernel
theorem sizes : (table s7_17).all (fun n => decide (2 ≤ (line n).card)) = true := by decide +kernel
def w0 : Ink := ⟨219673525124181157114007906273878501060908588873228463419678491071690636392380545419955741052149823307074953356878906672809660729424581625107514752271198216192,11⟩
def b0 : List Entry := [(133,1),(274,1),(552,1),(67,0),(1036,0),(112,2),(896,0),(6,6),(9,6),(10,7),(17,4),(20,3),(24,5),(33,8),(34,5),(36,4),(68,7),(72,3),(130,2),(136,4),(144,6),(160,7),(192,8),(257,9),(260,5),(264,8),(288,3),(320,4),(513,3),(514,4),(516,2),(528,9),(576,5),(1025,5),(1026,10),(1040,8),(1056,9),(1088,6),(1152,3),(1280,2),(1536,7),(2049,7),(2050,3),(2052,9),(2056,2),(2064,10),(2080,0),(2112,1),(2176,5),(2304,6),(2560,8),(3072,4)]
theorem ready0 : Ready s7_17 ban w0 :=
  prepare b0 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w1 : Ink := ⟨164755143843136303782813249224223495567951266211120388332093728279661264223362657624136293446669024632549781384401772205845426353196998144645429375218555777024,11⟩
def b1 : List Entry := [(133,1),(274,1),(552,2),(67,2),(1036,0),(112,0),(896,0),(6,8),(9,7),(10,6),(17,3),(20,5),(24,10),(33,5),(34,9),(36,3),(68,4),(72,8),(130,4),(136,3),(144,2),(160,6),(192,5),(257,8),(260,6),(264,4),(288,7),(320,3),(513,6),(514,3),(516,7),(528,4),(576,1),(1025,4),(1026,5),(1040,6),(1056,1),(1088,7),(1152,8),(1280,2),(1536,9),(2049,10),(2050,0),(2052,2),(2056,1),(2064,9),(2080,4),(2112,6),(2176,7),(2304,5),(2560,8),(3072,3)]
theorem ready1 : Ready s7_17 ban w1 :=
  prepare b1 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w2 : Ink := ⟨384428668967315229334380890543512024776971786887826997448476131613803390360233081956207155431407094598736796238536924315978511888671917024809274072803939995648,12⟩
def b2 : List Entry := [(133,1),(274,0),(552,2),(67,2),(1036,0),(112,1),(896,3),(6,8),(9,5),(10,4),(17,4),(20,3),(24,7),(33,7),(34,3),(36,6),(68,5),(72,3),(130,6),(136,9),(144,2),(160,8),(192,0),(257,6),(260,4),(264,8),(288,5),(320,7),(513,0),(514,10),(516,7),(528,6),(576,4),(1025,3),(1026,1),(1040,8),(1056,4),(1088,6),(1152,5),(1280,2),(1536,9),(2049,9),(2050,11),(2052,2),(2056,6),(2064,10),(2080,0),(2112,8),(2176,4),(2304,1),(2560,5),(3072,7)]
theorem ready2 : Ready s7_17 ban w2 :=
  prepare b2 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w3 : Ink := ⟨384428668967315229334380890548494165633595126550374220549620807027174666088925942043422208633852978190369370467805248974171463452529575622644938447223030890496,12⟩
def b3 : List Entry := [(133,1),(274,1),(552,1),(67,0),(1036,0),(112,2),(896,0),(6,3),(9,4),(10,8),(17,5),(20,8),(24,3),(33,8),(34,5),(36,4),(68,5),(72,7),(130,9),(136,5),(144,7),(160,6),(192,3),(257,2),(260,7),(264,6),(288,10),(320,9),(513,7),(514,10),(516,2),(528,6),(576,4),(1025,6),(1026,2),(1040,4),(1056,3),(1088,1),(1152,8),(1280,5),(1536,9),(2049,3),(2050,6),(2052,11),(2056,2),(2064,0),(2080,9),(2112,10),(2176,4),(2304,8),(2560,5),(3072,7)]
theorem ready3 : Ready s7_17 ban w3 :=
  prepare b3 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def w4 : Ink := ⟨439347050248359887556291152847118406037753274978531009849462452102581999734307155051446494178839499969537604890775967843015188294567883069636171860648751738880,11⟩
def b4 : List Entry := [(133,1),(274,1),(552,1),(67,2),(1036,0),(112,0),(896,0),(6,5),(9,3),(10,6),(17,7),(20,4),(24,5),(33,4),(34,9),(36,7),(68,8),(72,7),(130,7),(136,8),(144,3),(160,2),(192,4),(257,8),(260,6),(264,4),(288,5),(320,3),(513,5),(514,8),(516,3),(528,2),(576,6),(1025,9),(1026,4),(1040,6),(1056,3),(1088,5),(1152,10),(1280,2),(1536,7),(2049,0),(2050,3),(2052,2),(2056,10),(2064,9),(2080,6),(2112,1),(2176,5),(2304,7),(2560,4),(3072,8)]
theorem ready4 : Ready s7_17 ban w4 :=
  prepare b4 (by decide +kernel) (by decide +kernel) sizes (by decide +kernel)
def books : List Ink := [w0,w1,w2,w3,w4]
theorem ready : ∀ w ∈ books, Ready s7_17 ban w := by
  intro w hw
  simp only [books,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl
  · exact ready0
  · exact ready1
  · exact ready2
  · exact ready3
  · exact ready4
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
theorem colour : Solves s7_17 := by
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
end EFL13M33Three.Seven.Case17
