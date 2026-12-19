module
import all Mathlib.Data.List.Sort
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchLongFourNeedY0
public import EFL13.M33Three.ReciprocalTwoBatchLongMany
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY0.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
abbrev roots := FourY0.roots
theorem lab : Stripe3.Listed (base roots) roots := FourY0.lab
theorem tri : ∀ M ∈ base roots, M.card = 3 := FourY0.tri

def backs : List ℕ := [3582863703552528,3582863450911248,3582859676959248,3582859171676688,3582855397724688,3582855145083408,3582863703552288,3582863450911008,3582859676959008,3582859171676448,3582855397724448,3582855145083168,3582863703552513,3582863450911233,3582859676959233,3582859171676673,3582855397724673,3582855145083393,3582863703552033,3582863450910753,3582859676958753,3582859171676193,3582855397724193,3582855145082913,3582863703552258,3582863450910978,3582859676958978,3582859171676418,3582855397724418,3582855145083138,3582863703552018,3582863450910738,3582859676958738,3582859171676178,3582855397724178,3582855145082898]
theorem pos : 0 < backs.length := by decide
def code (k : ℕ) := backs.get ⟨k % backs.length,Nat.mod_lt _ pos⟩
theorem stableAll : backs.all (Slim.stable roots) = true := by decide +kernel
theorem code_ok (k : ℕ) : img (code k) 8191 = 8191 ∧ img (code k) 511 = 511 ∧
    moveEdgeOK roots roots (code k) = true := by
  have h : Slim.stable roots (code k) = true :=
    List.all_eq_true.mp stableAll _ (List.get_mem backs _)
  simp only [Slim.stable,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩
def back (k : ℕ) : Point ↪ Point := emb (code k) (code_ok k).1

def Sound (w : ℕ) : Prop :=
  Works firstNine (base roots) (colour w) ∧ ∃ P, LongBranches (base roots) (colour w) 0 P
def w18 : ℕ := (recBits% 11 0x1d0350211c12823042034044829010920a412821032053046008890a212414820c31442844808a10c214420620c218029051094120230310600a41201f)
def w19 : ℕ := (recBits% 11 0x3a061141182102203404642c8121a124148250420640a608c0112222424830c01462284488610a210310610a4140250450880c41201f)
def w25 : ℕ := (recBits% 11 0x1a8108e0941182102604406808c89902424829010921141481cc091321442484105208304600a21422804908810c214310610a2128240460620c014824)
def w26 : ℕ := (recBits% 11 0xe82d03502114128230420540880a90d0820a40a810c09802224288490820c414608a3124218428840c418429050092120230310600a41201f)
def w27 : ℕ := (recBits% 11 0x740d42a8350211c108130220340548290109211420829042063046048990820c410600a21402484588610a210310610a4140250450620c014824)
def w29 : ℕ := (recBits% 11 0xe82d0308a08c0880d0119132048684905209410814c09802244448810a21241c608a312022843085108188308520a0124240460620c014824)
def w40 : ℕ := (recBits% 11 0xe82d0150aa0d408450860940981101d91a4148084908a0840c6088890a210418828c31242444808a112214420620c0140250450620c014824)
def w41 : ℕ := (recBits% 11 0x740e80a8550611c12823042054068089050921041681902a0430244c8490820c308608c01442404508810c214310600a4120228440620c014824)
def w42 : ℕ := (recBits% 11 0x3a0740542a8308a10c208250420540548684908a0a4128210318322444488109210418820a21202284408610a18830052090114220310600a41201f)
def w50 : ℕ := (recBits% 11 0xe81d0108a10c208270220340564490109211416814c01122224408490820c4106189211422043085108188308520a0128228440620c014824)
def w52 : ℕ := (recBits% 11 0x1d030861041282302a04c0880cc8990a404248410520640a810c191222244084106208308608c01442444808a110218428620c0148248450880c41201f)
def w54 : ℕ := (recBits% 11 0x3a02a0d408450861041281701a02a4342484105209410814c0910214418820a21242444808a112214420620c0144240460620c014824)
def w57 : ℕ := (recBits% 11 0x350e1141181502603404644c8520a12420829039813004488410620a410600a214024c45089110218428520a2128240460620c014824)
def w63 : ℕ := (recBits% 11 0x6a0d4084704205406808c899024342484508209410814c190a21242083105184304600a21242444408510818830851094120230310600a41201f)
def w65 : ℕ := (recBits% 11 0xe80a8308a10c128230420540748490508a09410818c09802204288490620a410510921202284488810c214310600a4120228440620c014824)
def w67 : ℕ := (recBits% 11 0x741681a8308a1041281302203a4148084908a10410814c11813004408510620a3005109212022c428840c4184300520a2128240460620c014824)
def w70 : ℕ := (recBits% 11 0x35061141381302203405808c8d2021242282904a0840a608c09122224408410620830c510a11402444508810c188308520a0128228440620c014824)
def w74 : ℕ := (recBits% 11 0x3a0b40d41a8108e0941182102a0340448684904a0840c81502182222420838a214024c45089110214310610a0128240460620c014824)
def w78 : ℕ := (recBits% 11 0x741681a8708a10c2082502a0440580890520211416818c091222242083105208300518921222404488810c210310610a4140250450620c014824)
def w82 : ℕ := (recBits% 11 0x1a8350211420825046054098110159124248290109210416819029823004488891021041c618a21422804888a10a210310610a0128240460620c014824)
def w83 : ℕ := (recBits% 11 0xe8184504e0540981101a02b2264290920a4042082d032043046008890a20a410618a214228049091112220430620c0148240450620c014824)
def w84 : ℕ := (recBits% 11 0x6a0c2284304205407646905202124148250420640a608c09802244408410520830c51091114224430840c4184300520a2128240460620c014824)
def w85 : ℕ := (recBits% 11 0xe83a850820941081302203405808c8990242482901092043046048810a212420828c2180284500911102183184908a110190310600a80f01d)
def entry (i : ℕ) : ℕ := if i < 86 then (if i < 43 then (if i < 21 then (if i < 10 then 0 else (if i < 15 then 0 else (if i < 18 then 0 else (if i < 19 then w18 else (if i < 20 then w19 else 0))))) else (if i < 32 then (if i < 26 then (if i < 23 then 0 else (if i < 24 then 0 else (if i < 25 then 0 else w25))) else (if i < 29 then (if i < 27 then w26 else (if i < 28 then w27 else 0)) else (if i < 30 then w29 else 0))) else (if i < 37 then 0 else (if i < 40 then 0 else (if i < 41 then w40 else (if i < 42 then w41 else w42)))))) else (if i < 64 then (if i < 53 then (if i < 48 then 0 else (if i < 50 then 0 else (if i < 51 then w50 else (if i < 52 then 0 else w52)))) else (if i < 58 then (if i < 55 then (if i < 54 then 0 else w54) else (if i < 56 then 0 else (if i < 57 then 0 else w57))) else (if i < 61 then 0 else (if i < 62 then 0 else (if i < 63 then 0 else w63))))) else (if i < 75 then (if i < 69 then (if i < 66 then (if i < 65 then 0 else w65) else (if i < 67 then 0 else (if i < 68 then w67 else 0))) else (if i < 72 then (if i < 70 then 0 else (if i < 71 then w70 else 0)) else (if i < 73 then 0 else (if i < 74 then 0 else w74)))) else (if i < 80 then (if i < 77 then 0 else (if i < 78 then 0 else (if i < 79 then w78 else 0))) else (if i < 83 then (if i < 81 then 0 else (if i < 82 then 0 else w82)) else (if i < 84 then w83 else (if i < 85 then w84 else w85))))))) else 0
def keys : List ℕ := [666,702,900,902,903,904,908,910,911,912,914,915,916,917,918,923,924,925,927,928,929,933,934,936,942,943,947,948,952,954,961,962,966,972,973,975,977,979,982,984,985,988,996,997,998,999,1000,1003,1004,1005,1044,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1058,1059,1060,1061,1062,1063,1064,1066,1067,1068,1072,1073,1074,1075,1076,1077,1078,1079,1472,1476,1477,1478,1479,1483,1486,1487,1488,1489,1490,1491,1492,1496,1498,1499,1500,1501,1503,1504,1505,1506,1507,1509,1510,1512,1515,1517,1518,1519,1523,1525,1526,1530,1534,1535,1546,1804,1807,1817,1819,1822,1823,1826,1874,1901,1944,1946,1951,1953,1956,1958,2060,2078,2079,2083,2270,2272,2273,2274,2279,2284,2286,2288,2290,2292,2296,2298,2302,2343,2345,2355,2372,2412,2415,2416,2420,2421,2423,2428,2430,2431,2433,2440,2441,2442,2443,2444,2445,2446,2447,2520,2521,2522,2525,2526,2527,2528,2529,2531,2532,2533,2534,2535,2536,2537,2538,2539,2540,2541,2544,2545,2547,2549,2550,2551,2553,2554,2665,2668,2672,2673,2675,2684,2688,2691,2692,2695,2697,2808,2809,2810,2811,2812,2814,2815,2816,2817,2818,2819,2821,2822,2823,2824,2826,2828,2829,2830,2831,2832,2833,2834,2835,2836,2837,2838,2839,2840,2842,2843,2958,2959,2960,2961,2962,2966,2968,2972,2974,2978,2981,2985,2988,2989,2992,2993,2996,2997,2998,2999,3000,3002,3003,3004,3005,3007,3008,3009,3010,3013,3014,3015,3018,3019,3020,3023,3024,3025,3027,3028,3029,3031,3033,3034,3035,3036,3037,3038,3039,3040,3041,3042,3043,3045,3046,3048,3049,3051,3052,3054,3055,3057,3059,3062,3066,3072,3087]
def keyMask : ℕ := 0x8001044adb6ffebb9ce7bdf332245147c0000000000000000000000000000dfff5efdf000000000000000000000000000299100b120000000000000000000000000006eb3ffbe7000000000000000000ff02d0b1900000000010000802800000000045155087400000000000000000000000000000000000000000000008c000100000000000000000000000005285000000000020000004000000000004ca0090000000000000000000000000000000000000000000000000000000000000000400c468e96fbd1fc8f100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff1dfdffd00000000039f0134ab0460518c163b87dd1d000000000000000000000000000000000000000000000000040000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def wordMask : ℕ := 0x3c444a825407002e0c0000
def part0 : List ℕ := [18,19,25,26,27,29,40,41]
def part1 : List ℕ := [42,50,52,54,57,63,65,67]
def part2 : List ℕ := [70,74,78,82,83,84,85]
def ids : List ℕ := (part0 ++ (part1 ++ part2))
def ink (k : ℕ) : ℕ := entry (k / backs.length)
def usable (k : ℕ) : Bool := keyMask.testBit k && wordMask.testBit (k / backs.length)
def Certified (ids : List ℕ) : Prop := ∀ i ∈ ids, Sound (entry i)

theorem join {a b : List ℕ} (u : Certified a) (v : Certified b) : Certified (a ++ b) := by
  intro i h
  exact (List.mem_append.mp h).elim (u _) (v _)

theorem hits : keys.all usable = true := by decide +kernel
theorem keyCoverage : Bundles.unionBits (fun n : ℕ => 2^n) keys = keyMask := by decide +kernel
theorem coverage : Bundles.unionBits (fun n : ℕ => 2^n) ids = wordMask := by decide +kernel

theorem exactKey {k : ℕ} (h : usable k = true) : k ∈ keys := by
  have bit : keyMask.testBit k = true := (Bool.and_eq_true_iff.mp h).1
  rw [← keyCoverage] at bit
  obtain ⟨i,hi,ok⟩ := Bundles.useBit bit
  change (2^i : ℕ).testBit k = true at ok
  rw [Nat.testBit_two_pow] at ok
  exact (of_decide_eq_true ok : i = k) ▸ hi

theorem lookup {k : ℕ} (h : usable k = true) : k / backs.length ∈ ids := by
  have bit : wordMask.testBit (k / backs.length) = true := (Bool.and_eq_true_iff.mp h).2
  rw [← coverage] at bit
  obtain ⟨i,hi,ok⟩ := Bundles.useBit bit
  change (2^i : ℕ).testBit (k / backs.length) = true at ok
  rw [Nat.testBit_two_pow] at ok
  exact (of_decide_eq_true ok : i = k / backs.length) ▸ hi

theorem access (book : Certified ids) {k : ℕ} (hk : usable k = true) :
    firstNine.map (back k) = firstNine ∧ send (back k) (base roots) = base roots ∧
      Works firstNine (base roots) (colour (ink k)) ∧
      ∃ P, LongBranches (base roots) (colour (ink k)) 0 P := by
  obtain ⟨ok,P,ready⟩ := book _ (lookup hk)
  refine ⟨?_,moveEdgeOK_sound (code_ok k).1 (code_ok k).2.2,ok,P,ready⟩
  apply mask_injective
  rw [← img_mask (code k) _ (fun _ => rfl),firstMask,(code_ok k).2.1]

def paint (k m : ℕ) := col (ink k) (img (code k) m)
def quick (k : ℕ) (t : Rep) : Bool :=
  t.all fun m => decide (m < 8192) && paint k m != 0 &&
    t.all fun n => m == n || paint k m != paint k n

theorem quick_sound {k : ℕ} {t : Rep} (ok : quick k t = true) :
    Fits (fun e => colour (ink k) (e.map (back k))) 0 (base t) := by
  simp only [quick,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,
    Bool.or_eq_true,beq_iff_eq] at ok
  have val (m : ℕ) (hm : m ∈ t) :
      colour (ink k) ((EFLMask.decode 13 m).map (back k)) = paint k m := by
    have low : mask (EFLMask.decode 13 m) = m := EFLMask.mask_decode (n:=13) (ok m hm).1.1
    change col (ink k) (mask ((EFLMask.decode 13 m).map (back k))) =
      col (ink k) (img (code k) m)
    rw [← img_mask (code k) _ (fun _ => rfl),low]
  constructor
  · intro e he f hf eq
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
    change colour (ink k) ((EFLMask.decode 13 m).map (back k)) =
      colour (ink k) ((EFLMask.decode 13 n).map (back k)) at eq
    rw [val m hm,val n hn] at eq
    exact congrArg (EFLMask.decode 13) (((ok m hm).2 n hn).resolve_right (fun ne => ne eq))
  intro e he
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  change colour (ink k) ((EFLMask.decode 13 m).map (back k)) ≠ 0
  rw [val m hm]
  exact (ok m hm).1.2

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY0.Words
