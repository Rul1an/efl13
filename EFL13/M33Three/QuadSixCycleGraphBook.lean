module
public import EFL13.M33Three.PivotMap
public import Mathlib.Tactic.FinCases
@[expose] public section
namespace EFL13M33Three.SixCycles.GraphBook
open EFL13M33Stars
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def pairs : List (Nat × Nat) := (List.range 6).flatMap (fun x =>
  (((List.range 6).filter (x < ·)).map fun y => (x,y)))
def edges (m : Nat) := ((pairs.zipIdx.filter (fun t => m.testBit t.2)).map (fun t => mask t.1.1 ||| mask t.1.2))
def valid (m : Nat) := (List.range 6).all (fun x =>
  let deg := (edges m).countP (fun e => e.testBit x)
  deg == 0 || deg == 2)
def movedEdges (w m target : Nat) :=
  let moved := (edges m).map (image w)
  image w 63 == 63 && moved.all (edges target).contains && (edges target).all moved.contains
def normal : List Nat := [0, 21041, 21280, 23040, 28672, 28707]
def witnesses : List (Nat × Nat × Nat) := [(0,0,5517840),(35,28672,2164035),(69,28672,2183235),(102,23040,1069890),(137,28672,2428995),(170,23040,1377090),(204,23040,1388610),(273,28672,5378115),(306,23040,5309250),(340,23040,5320770),(408,23040,5443650),(518,28672,2184195),(549,23040,1070130),(579,23040,1066290),(608,28672,2184240),(684,21280,336705),(714,21280,340545),(820,21280,5251905),(850,21280,5255745),(1034,28672,2429955),(1065,23040,1377330),(1132,21280,336945),(1155,23040,1312050),(1184,28672,2430000),(1222,21280,217665),(1336,21280,5374785),(1426,21280,5440065),(1548,23040,1389570),(1609,21280,341025),(1669,21280,218145),(1728,23040,1389600),(1880,21041,5321280),(1940,21041,5444160),(2066,28672,5379075),(2097,23040,5309490),(2164,21280,5252145),(2232,21280,5375025),(2307,23040,4261170),(2336,28672,5379120),(2374,21280,3166785),(2442,21280,3473985),(2580,23040,5321730),(2641,21280,5256225),(2776,21041,5321760),(2821,21280,3167265),(2880,23040,5321760),(2956,21041,3478080),(3096,23040,5444610),(3217,21280,5440545),(3284,21041,5444640),(3337,21280,3474465),(3404,21041,3478560),(3456,23040,5444640),(4108,28672,2441475),(4169,23040,1392690),(4202,21280,344625),(4229,23040,1331250),(4262,21280,283185),(4288,28672,2441520),(4440,21280,5386305),(4500,21280,5447745),(4618,23040,1393410),(4649,21280,344865),(4739,21280,214305),(4768,23040,1393440),(4920,21041,5317440),(5010,21041,5448000),(5126,23040,1331970),(5157,21280,283425),(5187,21280,275745),(5216,23040,1332000),(5428,21041,5378880),(5458,21041,5386560),(5632,28672,2442000),(5905,28707,2442000),(6264,21041,5317680),(6324,21041,5379120),(6354,28707,2441520),(6444,28707,5379120),(6474,21041,2441520),(6534,21041,2380080),(6680,21280,5387265),(6801,21041,5387280),(6921,21041,2442000),(7040,21280,5387280),(7188,21280,5448705),(7249,21041,5448720),(7429,21041,2380560),(7488,21280,5448720),(8212,28672,5390595),(8273,23040,5324850),(8306,21280,5259825),(8408,21280,5390385),(8453,23040,4280370),(8486,21280,4215345),(8512,28672,5390640),(8588,21280,3481665),(8722,23040,5325570),(8753,21280,5260065),(8888,21041,5325600),(8963,21280,3163425),(8992,23040,5325600),(9098,21041,3481920),(9336,21041,5325360),(9396,28707,2430000),(9426,21041,5390640),(9516,21041,2430000),(9546,28707,5390640),(9606,21041,4346160),(9752,21280,5391105),(9873,21041,5391120),(9993,21041,2438160),(10112,21280,5391120),(10246,23040,4281090),(10277,21280,4215585),(10307,21280,4207905),(10336,23040,4281120),(10412,21041,2429760),(10442,21041,2437440),(10752,28672,5391120),(10889,28707,5391120),(11276,21280,3482625),(11337,21041,3482640),(11397,21041,4346640),(11456,21280,3482640),(12312,23040,5456130),(12433,21280,5455905),(12466,21041,5456160),(12553,21280,3489825),(12586,21041,3490080),(12672,23040,5456160),(13330,21280,5456385),(13361,21041,5456400),(13571,21041,2372880),(13600,21280,5456400),(14346,21280,3490305),(14377,21041,3490320),(14467,21041,4338960),(14496,21280,3490320),(15360,23040,5456400),(16408,28672,5513475),(16529,23040,5509170),(16562,21280,5505585),(16596,21280,5513265),(16649,23040,4526130),(16682,21280,4522545),(16716,21280,4530225),(16768,28672,5513520),(17016,28707,2184240),(17076,21041,5509680),(17106,21041,5513520),(17196,21041,4526640),(17226,21041,4530480),(17286,28707,5513520),(17426,23040,5509890),(17457,21280,5505825),(17524,21041,5509920),(17667,21280,3409185),(17696,23040,5509920),(17734,21041,3297600),(17940,21280,5513985),(18001,21041,5514000),(18181,21041,2315280),(18240,21280,5514000),(18442,23040,4526850),(18473,21280,4522785),(18540,21041,4526880),(18563,21280,4392225),(18592,23040,4526880),(18630,21041,2314560),(18956,21280,4530945),(19017,21041,4530960),(19077,21041,3298320),(19136,21280,4530960),(19456,28672,5514000),(19525,28707,5514000),(20500,23040,5517570),(20561,21280,5517345),(20594,21041,5517600),(20741,21280,3428385),(20774,21041,3428640),(20800,23040,5517600),(21010,21280,5517825),(21041,21041,5517840),(21251,21041,2311440),(21280,21280,5517840),(22534,21280,3428865),(22565,21041,3428880),(22595,21041,4400400),(22624,21280,3428880),(23040,23040,5517840),(24588,23040,4534530),(24649,21280,4534305),(24682,21041,4534560),(24709,21280,4411425),(24742,21041,4411680),(24768,23040,4534560),(25098,21280,4534785),(25129,21041,4534800),(25219,21041,3294480),(25248,21280,4534800),(25606,21280,4411905),(25637,21041,4411920),(25667,21041,3417360),(25696,21280,4411920),(26112,23040,4534800),(28672,28672,5517840),(28707,28707,5517840)]
def covered (m : Nat) := !valid m || (witnesses.map Prod.fst).contains m
private theorem block0 : (List.range 1024).all (fun k => covered (0+k)) = true := by decide +kernel
private theorem block1 : (List.range 1024).all (fun k => covered (1024+k)) = true := by decide +kernel
private theorem block2 : (List.range 1024).all (fun k => covered (2048+k)) = true := by decide +kernel
private theorem block3 : (List.range 1024).all (fun k => covered (3072+k)) = true := by decide +kernel
private theorem block4 : (List.range 1024).all (fun k => covered (4096+k)) = true := by decide +kernel
private theorem block5 : (List.range 1024).all (fun k => covered (5120+k)) = true := by decide +kernel
private theorem block6 : (List.range 1024).all (fun k => covered (6144+k)) = true := by decide +kernel
private theorem block7 : (List.range 1024).all (fun k => covered (7168+k)) = true := by decide +kernel
private theorem block8 : (List.range 1024).all (fun k => covered (8192+k)) = true := by decide +kernel
private theorem block9 : (List.range 1024).all (fun k => covered (9216+k)) = true := by decide +kernel
private theorem block10 : (List.range 1024).all (fun k => covered (10240+k)) = true := by decide +kernel
private theorem block11 : (List.range 1024).all (fun k => covered (11264+k)) = true := by decide +kernel
private theorem block12 : (List.range 1024).all (fun k => covered (12288+k)) = true := by decide +kernel
private theorem block13 : (List.range 1024).all (fun k => covered (13312+k)) = true := by decide +kernel
private theorem block14 : (List.range 1024).all (fun k => covered (14336+k)) = true := by decide +kernel
private theorem block15 : (List.range 1024).all (fun k => covered (15360+k)) = true := by decide +kernel
private theorem block16 : (List.range 1024).all (fun k => covered (16384+k)) = true := by decide +kernel
private theorem block17 : (List.range 1024).all (fun k => covered (17408+k)) = true := by decide +kernel
private theorem block18 : (List.range 1024).all (fun k => covered (18432+k)) = true := by decide +kernel
private theorem block19 : (List.range 1024).all (fun k => covered (19456+k)) = true := by decide +kernel
private theorem block20 : (List.range 1024).all (fun k => covered (20480+k)) = true := by decide +kernel
private theorem block21 : (List.range 1024).all (fun k => covered (21504+k)) = true := by decide +kernel
private theorem block22 : (List.range 1024).all (fun k => covered (22528+k)) = true := by decide +kernel
private theorem block23 : (List.range 1024).all (fun k => covered (23552+k)) = true := by decide +kernel
private theorem block24 : (List.range 1024).all (fun k => covered (24576+k)) = true := by decide +kernel
private theorem block25 : (List.range 1024).all (fun k => covered (25600+k)) = true := by decide +kernel
private theorem block26 : (List.range 1024).all (fun k => covered (26624+k)) = true := by decide +kernel
private theorem block27 : (List.range 1024).all (fun k => covered (27648+k)) = true := by decide +kernel
private theorem block28 : (List.range 1024).all (fun k => covered (28672+k)) = true := by decide +kernel
private theorem block29 : (List.range 1024).all (fun k => covered (29696+k)) = true := by decide +kernel
private theorem block30 : (List.range 1024).all (fun k => covered (30720+k)) = true := by decide +kernel
private theorem block31 : (List.range 1024).all (fun k => covered (31744+k)) = true := by decide +kernel
private theorem allBlocks (b : Fin 32) :
    (List.range 1024).all (fun k => covered (1024*b.val+k)) = true := by
  fin_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
private theorem lookup (m : Nat) (small : m < 32768) : covered m = true := by
  let b : Fin 32 := ⟨m/1024,by omega⟩
  have hk : m % 1024 ∈ List.range 1024 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have ok := List.all_eq_true.mp (allBlocks b) (m%1024) hk
  change covered (1024*(m/1024) + m%1024) = true at ok
  have eq : 1024*(m/1024) + m%1024 = m := by omega
  exact eq ▸ ok
private theorem verified : witnesses.all (fun t => normal.contains t.2.1 &&
    movedEdges t.2.2 t.1 t.2.1) = true := by decide +kernel
theorem normalize {m : Nat} (small : m < 32768) (v : valid m = true) :
    ∃ t ∈ normal, ∃ w, movedEdges w m t = true := by
  have key := lookup m small
  simp only [covered,v,Bool.not_true,Bool.false_or] at key
  obtain ⟨entry,h,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp key)
  obtain ⟨target,moved⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified entry h)
  exact ⟨entry.2.1,List.contains_iff_mem.mp target,entry.2.2,eq ▸ moved⟩
theorem cardinalities : witnesses.length = 208 ∧ normal.length = 6 := by decide +kernel
end EFL13M33Three.SixCycles.GraphBook
