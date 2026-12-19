module
import all Mathlib.Data.List.Sort
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchLongNeedY0
public import EFL13.M33Three.ReciprocalTwoBatchLongMany
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY0.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
abbrev roots := BankY0.roots
theorem lab : Stripe3.Listed (base roots) roots := BankY0.lab
theorem tri : ∀ M ∈ base roots, M.card = 3 := BankY0.tri

def backs : List ℕ := [3582863703552528,3582863450911248,3582863135355408,3582862882714128,3582850821734928,3582851038986768,3582849779712528,3582850565161488,3582846275113488,3582845485732368,3582846743040528,3582846521856528,3582858841252368,3582859626701328,3582858367427088,3582858584678928,3582854294630928,3582854073446928,3582855330755088,3582854541373968,3582841977078288,3582842227753488,3582841408881168,3582841659556368,3582863703552288,3582863450911008,3582863135355168,3582862882713888,3582850821734688,3582851038986528,3582849779712288,3582850565161248,3582846275113248,3582845485732128,3582846743040288,3582846521856288,3582858841252128,3582859626701088,3582858367426848,3582858584678688,3582854294630688,3582854073446688,3582855330754848,3582854541373728,3582841977078048,3582842227753248,3582841408880928,3582841659556128,3582863703552513,3582863450911233,3582863135355393,3582862882714113,3582850821734913,3582851038986753,3582849779712513,3582850565161473,3582846275113473,3582845485732353,3582846743040513,3582846521856513,3582858841252353,3582859626701313,3582858367427073,3582858584678913,3582854294630913,3582854073446913,3582855330755073,3582854541373953,3582841977078273,3582842227753473,3582841408881153,3582841659556353,3582863703552033,3582863450910753,3582863135354913,3582862882713633,3582850821734433,3582851038986273,3582849779712033,3582850565160993,3582846275112993,3582845485731873,3582846743040033,3582846521856033,3582858841251873,3582859626700833,3582858367426593,3582858584678433,3582854294630433,3582854073446433,3582855330754593,3582854541373473,3582841977077793,3582842227752993,3582841408880673,3582841659555873,3582863703552258,3582863450910978,3582863135355138,3582862882713858,3582850821734658,3582851038986498,3582849779712258,3582850565161218,3582846275113218,3582845485732098,3582846743040258,3582846521856258,3582858841252098,3582859626701058,3582858367426818,3582858584678658,3582854294630658,3582854073446658,3582855330754818,3582854541373698,3582841977078018,3582842227753218,3582841408880898,3582841659556098,3582863703552018,3582863450910738,3582863135354898,3582862882713618,3582850821734418,3582851038986258,3582849779712018,3582850565160978,3582846275112978,3582845485731858,3582846743040018,3582846521856018,3582858841251858,3582859626700818,3582858367426578,3582858584678418,3582854294630418,3582854073446418,3582855330754578,3582854541373458,3582841977077778,3582842227752978,3582841408880658,3582841659555858]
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
def w0 : ℕ := (recBits% 11 0x390b2058184504a08c1081101a02b01600a8950aa042682904a062204288410620a41060092122228430840a4124240450620c014824)
def w1 : ℕ := (recBits% 11 0x720c2284104205c05808c01512a14248410520941081cb191222244085106208308608c0124220428520a2128240460620c014824)
def w2 : ℕ := (recBits% 11 0x721641c8108e08c0a81101a02b005448490820b40a588b09122144248410718624848890114224430840a0128228440620c014824)
def w3 : ℕ := (recBits% 11 0xd82b0308a10c2082504204405602a895021242284104a0840c814b1912214424841062083044808a10a21029051094120230310600a41201f)
def w4 : ℕ := (recBits% 11 0x3606c04228250420540981101d802a254284504a0840c810b11612c04488510920a3044808b10c214420520a2128240460620c014824)
def w5 : ℕ := (recBits% 11 0x6c0d808450460540980d01602303544a810921142082102a042c4584b0112220428828c31202284488810c21429051094120230310600a41201f)
def w6 : ℕ := (recBits% 11 0x720c228430820940a81301602303544a810921141481902a042c458489110212420828c11802484889011021842850094120230310600a41201f)
def w7 : ℕ := (recBits% 11 0x720d838450820941182102a02c04604a8950aa0426821032052204288410620a41060092114224428520a0124240460620c014824)
def entry (i : ℕ) : ℕ := if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then w0 else w1) else (if i < 3 then w2 else w3)) else (if i < 6 then (if i < 5 then w4 else w5) else (if i < 7 then w6 else w7))) else 0
def keys : List ℕ := [0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,19,20,21,22,23,24,25,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,64,65,66,67,68,69,70,71,72,73,74,75,77,78,79,80,81,82,83,84,85,86,87,88,89,91,92,93,95,96,97,98,99,100,101,103,104,105,106,107,110,111,112,113,114,115,116,119,121,122,123,124,125,126,127,128,129,131,133,134,136,137,138,139,140,141,142,143,144,146,147,148,150,151,153,155,156,158,159,160,161,162,164,166,167,171,172,173,175,176,177,180,183,185,187,189,190,192,193,194,195,198,199,202,203,204,206,207,211,212,213,221,225,229,231,232,233,236,238,239,241,243,244,246,247,251,253,254,256,259,264,266,268,269,272,277,278,280,283,288,289,290,291,292,293,294,295,296,297,298,299,300,301,303,305,306,307,308,310,311,315,316,317,318,319,328,330,333,335,336,337,338,340,342,343,346,347,348,350,351,356,359,361,364,372,373,375,379,381,382,384,385,386,392,395,396,397,399,403,404,405,408,416,419,420,422,423,424,428,429,442,443,445,446,460,461,463,464,465,469,486,488,496,497,522,524,558,565,576,580,581,584,585,587,589,590,592,594,595,599,603,604,607,610,611,614,615,616,617,620,622,623,628,634,647,648,652,656,660,668,673,677,679,681,682,693,696,697,705,713,717,721,722,727,728,733,734,735,740,743,744,748,756,757,771,775,780,783,864,867,868,869,870,872,874,877,884,890,896,960,1121,1122]
def keyMask : ℕ := 0x6000000000000000000000000000000000000000100000000000000010410257900000000000000000000908800301190e1862202032006a2101111800410d3cc988d6b310020400000001400000301400023b0006c0031d90138b90768b01290dcd7a500f8debfff0961350968dad3a22038dccf6a93b8d7daddff6bfe9fcfbfbbffefffbffffefffbfbfdff
def wordMask : ℕ := 0xff
def part0 : List ℕ := [0,1,2,3,4,5,6,7]
def ids : List ℕ := part0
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

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY0.Words
