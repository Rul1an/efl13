module
import all Mathlib.Data.List.Sort
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchLongFourNeedY2
public import EFL13.M33Three.ReciprocalTwoBatchLongMany
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY2.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
abbrev roots := FourY2.roots
theorem lab : Stripe3.Listed (base roots) roots := FourY2.lab
theorem tri : ∀ M ∈ base roots, M.card = 3 := FourY2.tri

def backs : List ℕ := [3582863703552528,3582863702569488,3582863703548688,3582863702565648,3582859674801168,3582859673818128,3582859674797328,3582859673814288,3582863703552513,3582863702569473,3582863703548673,3582863702565633,3582859674801153,3582859673818113,3582859674797313,3582859673814273,3582863451885618,3582863450902578,3582863451881778,3582863450898738,3582855394382898,3582855393399858,3582855394379058,3582855393396018,3582863451885603,3582863450902563,3582863451881763,3582863450898723,3582855394382883,3582855393399843,3582855394379043,3582855393396003,3582859171467348,3582859170484308,3582859171463508,3582859170480468,3582855142715988,3582855141732948,3582855142712148,3582855141729108,3582859171467333,3582859170484293,3582859171463493,3582859170480453,3582855142715973,3582855141732933,3582855142712133,3582855141729093]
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
def w16 : ℕ := (recBits% 11 0x780f008450820940a813022034055049010520940c810c09422825009191222228049090116218428840c4184288500941202302a04a0900c814)
def w23 : ℕ := (recBits% 11 0x1e05c078042284104e0440650490d04a0840c814c1180282500909121442845009112022c428600a41442804a0921182202a04a0900c814)
def w24 : ℕ := (recBits% 11 0x1e0508a10c1282304204c0880ea05402404648c105a0640a810c11812825009091314624845089110218420620c2180290510941202302804a0900c814)
def w27 : ℕ := (recBits% 11 0x7804c38430460840a8130220340550290920a40414821039813005049112022628850892110218428840c0148288490901182202a04a0900c814)
def w29 : ℕ := (recBits% 11 0x78042284308208c1081701a02281482901052094108190298130050c91121224288500921222404508910c180290510941202282a04a0900c814)
def w32 : ℕ := (recBits% 11 0x3c0211c1282302a04406502909192304148250420640a608c09432444849011214024c4488810c214420610a41442804a0921182202a04a0900c814)
def w34 : ℕ := (recBits% 11 0xcc18450820941182102a03a815009011920b40c810c11432444849011121c4345189212022043085108188308510a0128240460520a012814)
def w37 : ℕ := (recBits% 11 0x7817008430460840b80d0160228148682904a0840c608a09222424488891014428450092120220430850c0148288490901182202a04a0900c814)
def w45 : ℕ := (recBits% 11 0xf02e0108609c0a81301a02c0450490d0420640a608c09802825009112122428049090112220438620c2180290510941202282a04a0900c814)
def w49 : ℕ := (recBits% 11 0x3c0a1142082702a04c0680b01140a804849052020840c814c19402444849011222228049090114224440850c4184290490901182202a04a0900c814)
def w50 : ℕ := (recBits% 11 0xf018410460840a8110194024241681902a04304504a0122240448888a214228049889110218428630a41442804a0921182202a04a0900c814)
def w53 : ℕ := (recBits% 11 0xf01e0108a10c1282102a04c0880ea0921a0a41081902982302504901121422444808b10c214420620c2180290510901182202a04a0900c814)
def w55 : ℕ := (recBits% 11 0xf01e0130a60cc084704a08c0a80d01141a424828c90498028248890920224440878a21422444508810a210310600a2140240460520a012814)
def w59 : ℕ := (recBits% 11 0x3c078042284104a05c0680b011402434148250420640a60ca11412804848911114428450091120228440850c4184290500921202302804a0900c814)
def w61 : ℕ := (recBits% 11 0x1e05c061041282304204c0880ca0120a0a41282103981300500919121422484808b10c214310610c01442804a0921182202a04a0900c814)
def w62 : ℕ := (recBits% 11 0xf028450861041381302203405502a012124148082904207304604a01232224405009212022c430851081842904a0921182202a04a0900c814)
def entry (i : ℕ) : ℕ := if i < 63 then (if i < 31 then (if i < 15 then 0 else (if i < 23 then (if i < 19 then (if i < 17 then (if i < 16 then 0 else w16) else 0) else 0) else (if i < 27 then (if i < 25 then (if i < 24 then w23 else w24) else 0) else (if i < 29 then (if i < 28 then w27 else 0) else (if i < 30 then w29 else 0))))) else (if i < 47 then (if i < 39 then (if i < 35 then (if i < 33 then (if i < 32 then 0 else w32) else (if i < 34 then 0 else w34)) else (if i < 37 then 0 else (if i < 38 then w37 else 0))) else (if i < 43 then 0 else (if i < 45 then 0 else (if i < 46 then w45 else 0)))) else (if i < 55 then (if i < 51 then (if i < 49 then 0 else (if i < 50 then w49 else w50)) else (if i < 53 then 0 else (if i < 54 then w53 else 0))) else (if i < 59 then (if i < 57 then (if i < 56 then w55 else 0) else 0) else (if i < 61 then (if i < 60 then w59 else 0) else (if i < 62 then w61 else w62)))))) else 0
def keys : List ℕ := [768,769,770,771,776,778,780,781,784,789,791,793,795,796,799,1108,1110,1112,1113,1115,1118,1120,1121,1125,1127,1128,1134,1135,1136,1137,1138,1139,1140,1141,1142,1143,1145,1146,1148,1149,1150,1157,1165,1167,1169,1175,1182,1296,1298,1299,1300,1301,1302,1305,1312,1313,1314,1316,1317,1318,1319,1321,1324,1325,1327,1328,1329,1330,1331,1332,1333,1334,1335,1338,1339,1340,1341,1342,1397,1399,1403,1405,1409,1410,1416,1420,1421,1422,1426,1427,1429,1434,1436,1537,1540,1543,1550,1551,1558,1559,1574,1575,1632,1639,1660,1776,1778,1781,1784,1788,1790,1791,1797,1798,1799,1805,1807,1809,1818,1823,2160,2161,2162,2164,2165,2166,2167,2170,2171,2174,2175,2176,2179,2180,2181,2182,2184,2185,2186,2187,2188,2191,2192,2193,2194,2195,2196,2197,2202,2203,2204,2205,2375,2405,2407,2418,2434,2439,2440,2544,2545,2547,2548,2550,2551,2552,2554,2555,2556,2557,2558,2560,2561,2562,2563,2565,2567,2569,2570,2572,2573,2574,2577,2578,2580,2581,2583,2585,2587,2588,2591,2644,2832,2833,2834,2835,2836,2837,2838,2839,2840,2841,2844,2845,2846,2847,2849,2850,2851,2852,2853,2855,2856,2857,2859,2862,2864,2865,2866,2867,2868,2869,2870,2872,2873,2874,2875,2876,2877,2878,2929,2932,2934,2939,2940,2952,2953,2954,2968,2974,2976,3003,3012,3013,3016,3021,3023]
def keyMask : ℕ := 0xa130080000014100070018520000000000007f7f4bbef3ff0000000000000000000000000000000000000000000000100000000000009ab676af7ddb0000000000000000000000000184000400a00000008000000000000000000000000000000000000000003c3f9f79ccf70000000000000000000000000000000000000000000000000000000000000000000000000000000000008402a0e0d12500000000000000000000000000001000008100000000000000c000c0c092000000000000000000000000142c710628a00000000000007cffb2f7027d00000000000000000000000000004082a02076ffc1a34b5000000000000000000000000000000000000000000000000000000000000000000000000000009aa1350f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def wordMask : ℕ := 0x68a6202529810000
def part0 : List ℕ := [16,23,24,27,29,32,34,37]
def part1 : List ℕ := [45,49,50,53,55,59,61,62]
def ids : List ℕ := (part0 ++ part1)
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

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY2.Words
